/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7p59
public import Library.Steps.P6l43b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7Q61C

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The cluster of a top face: the set of the labels of its vertices. -/
noncomputable def clusterOf {Q : CoxFactor} (s : faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) : Finset (Q.B →₀ ℝ) :=
  s.1.image CPFVtx.root

/-- `Z_k`: the top cycles over `ℂ` that are zero on every facet over a cluster of rank at least `k`. The function `rk` numbers the
clusters `0, 1, 2, …`; so `Z_k` is the space of the top cycles that vanish on the facets over all but the first `k` clusters. -/
noncomputable def prefixZ (Q : CoxFactor) (rk : Finset (Q.B →₀ ℝ) → ℕ) (k : ℕ) :
    Submodule ℂ (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) → ℂ) :=
  LinearMap.ker (P7P59.bdC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ⊓
    { carrier := {x | ∀ s, k ≤ rk (clusterOf s) → x s = 0}
      add_mem' := fun ha hb s hs => by rw [Pi.add_apply, ha s hs, hb s hs, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hx s hs => by rw [Pi.smul_apply, hx s hs, smul_zero] }

/-- There is an isomorphism `U⁺ → U⁻` of `ℂW`-modules that maps `U⁺ ∩ Z_k` onto `U⁻ ∩ Z_k` for every `k`. -/
def OneIndex (Q : CoxFactor) (rk : Finset (Q.B →₀ ℝ) → ℕ) : Prop :=
  ∃ e : P7P59.Uplus Q ≃ₗ[ℂ] P7P59.Uminus Q,
    (∀ (w : Q.G) (x : P7P59.Uplus Q) (hx : P7P59.wAct Q w x.1 ∈ P7P59.Uplus Q),
      P7P59.wAct Q w (e x).1 = (e ⟨P7P59.wAct Q w x.1, hx⟩).1) ∧
    ∀ (k : ℕ) (x : P7P59.Uplus Q), x.1 ∈ prefixZ Q rk k ↔ (e x).1 ∈ prefixZ Q rk k

/--
(1) for every numbering `rk` of the clusters there is no isomorphism `U⁺ → U⁻` of `ℂW`-modules that maps `U⁺ ∩ Z_k` onto `U⁻ ∩ Z_k` for every `k`;
(2) for every non-empty face `f` of the parking complex there is a `w` for which neither `S ∘ w` nor `SR ∘ w` maps a face of the rotation orbit of `f`
onto itself;
(3) no rotation orbit of non-empty faces is stable under `W`. -/
def UNIT_P7Q61C : Prop :=
  ∀ (Q : CoxFactor) (e : Q.B ≃ Fin 3), (∀ i j, Q.M (e.symm i) (e.symm j) = _root_.CoxeterMatrix.A 3 i j) →
    (∀ rk : Finset (Q.B →₀ ℝ) → ℕ, Set.InjOn rk (P6V.clusters Q.chi) → ¬ OneIndex Q rk) ∧
    (∀ f ∈ cpf Q.cs Q.chi, f.Nonempty → ∃ w : Q.G, ∀ (F : Refl) (j : ℕ),
      (f.image ((Rx Q.chi)^[j])).image (Tmap Q.chi F w) ≠ f.image ((Rx Q.chi)^[j])) ∧
    ∀ f ∈ cpf Q.cs Q.chi, f.Nonempty → ¬ ∀ w : Q.G, ∃ j : ℕ, f.image (act Q.cs w) = f.image ((Rx Q.chi)^[j])

end P7Q61C

namespace HXP7Q61CAux

open Finset F1 F16 F18 P7P59 P7Q61C

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private push_comp push_congr push_id push_commutes_act from Library.Steps.P7p59
open private orientation_agrees from Library.Steps.P7smod
open private boundary_pushC_of_isSimpAut from Library.Steps.Rotho
open private cluster_iff cpf_iff cfacet_card cfacet_root cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vtx
  ridge_clusters ridge_reflection from Library.Steps.P6l43b

/-! ## 1. The sign character -/

/-- The determinant character of `W`: `-1` at every simple reflection. -/
noncomputable def eps {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : W →* ℤˣ :=
  cs.lift ⟨fun _ => -1, fun i j => by simp⟩

theorem eps_simple {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) : eps cs (cs.simple i) = -1 := by
  unfold eps
  exact cs.lift_apply_simple _ i

theorem eps_reflection {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    eps cs t = -1 := by
  obtain ⟨w, i, rfl⟩ := ht
  rw [map_mul, map_mul, eps_simple, map_inv, mul_comm (eps cs w), mul_assoc, mul_inv_cancel, mul_one]

/-! ## 2. Signed permutations of the top faces -/

section Push

variable {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}

theorem isgn_unit (f : V → V) (s : Finset V) : P4THIV.isgn f s = 1 ∨ P4THIV.isgn f s = -1 :=
  neg_one_pow_eq_or ℤ _

theorem isgn_ne (f : V → V) (s : Finset V) : ((P4THIV.isgn f s : ℤ) : ℂ) ≠ 0 := by
  rcases isgn_unit f s with h | h <;> rw [h] <;> norm_num

/-- The image of a face under a simplicial automorphism. -/
theorem image_mem (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) {k : ℤ} (s : faces Δ k) :
    s.1.image f ∈ faces Δ k := by
  have hs := Finset.mem_filter.1 s.2
  refine Finset.mem_filter.2 ⟨(hf.2 _ (hfaces _ hs.1)).1 hs.1, ?_⟩
  rw [Finset.card_image_of_injOn (hf.1.injOn.mono (hfaces _ hs.1))]
  exact hs.2

theorem image_inj (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) {k : ℤ} {s t : faces Δ k}
    (h : s.1.image f = t.1.image f) : s = t := by
  apply Subtype.ext
  have hs := hfaces _ (Finset.mem_filter.1 s.2).1
  have ht := hfaces _ (Finset.mem_filter.1 t.2).1
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, he⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem f hv)
    exact hf.1.injOn (ht hu) (hs hv) he ▸ hu
  · intro hv
    obtain ⟨u, hu, he⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem f hv)
    exact hf.1.injOn (hs hu) (ht hv) he ▸ hu

theorem push_apply (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) {k : ℤ} (x : faces Δ k → ℂ)
    {s t : faces Δ k} (h : t.1 = s.1.image f) : pushMapC Δ k f x t = ((P4THIV.isgn f s.1 : ℤ) : ℂ) * x s := by
  change ∑ r, ((P4THIV.pushMatrix Δ k f t r : ℤ) : ℂ) * x r = _
  rw [Finset.sum_eq_single s]
  · unfold P4THIV.pushMatrix
    rw [ite_eq_left h.symm]
  · intro r _ hr
    unfold P4THIV.pushMatrix
    rw [ite_eq_right (fun h' => hr (image_inj hfaces hf (h'.trans h))), Int.cast_zero, zero_mul]
  · simp

theorem exists_pre (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) {k : ℤ} (t : faces Δ k) :
    ∃ s : faces Δ k, t.1 = s.1.image f := by
  have hinj : Function.Injective (fun s : faces Δ k => (⟨s.1.image f, image_mem hfaces hf s⟩ : faces Δ k)) :=
    fun s t h => image_inj hfaces hf (congrArg Subtype.val h)
  obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 hinj) t
  exact ⟨s, (congrArg Subtype.val hs).symm⟩

/-- An eigenvector of a signed permutation vanishes at a face if and only if it vanishes at the image. -/
theorem eig_zero (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) {k : ℤ} {x : faces Δ k → ℂ} {c : ℂ}
    (hc : c ≠ 0) (hx : pushMapC Δ k f x = c • x) {s t : faces Δ k} (h : t.1 = s.1.image f) : x t = 0 ↔ x s = 0 := by
  have h1 := push_apply hfaces hf x h
  rw [hx, Pi.smul_apply, smul_eq_mul] at h1
  constructor
  · intro h0
    rw [h0, mul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (isgn_ne f s.1)
  · intro h0
    rw [h0, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc

theorem push_single (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) {k : ℤ} {s t : faces Δ k}
    (h : t.1 = s.1.image f) : pushMapC Δ k f (Pi.single s 1) = ((P4THIV.isgn f s.1 : ℤ) : ℂ) • Pi.single t 1 := by
  funext r
  obtain ⟨u, hu⟩ := exists_pre hfaces hf r
  rw [push_apply hfaces hf _ hu, Pi.smul_apply, smul_eq_mul]
  by_cases hus : u = s
  · subst hus
    have : r = t := Subtype.ext (hu.trans h.symm)
    subst this
    simp
  · have : r ≠ t := fun h' => hus (image_inj hfaces hf (hu.symm.trans ((congrArg Subtype.val h').trans h)))
    rw [Pi.single_eq_of_ne hus, Pi.single_eq_of_ne this, mul_zero, mul_zero]

theorem bdC_push (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) (m n : ℤ) (x : faces Δ m → ℂ) :
    bdC Δ m n (pushMapC Δ m f x) = pushMapC Δ n f (bdC Δ m n x) := by
  have hZ : bdMatrix Δ m n * P4THIV.pushMatrix Δ m f = P4THIV.pushMatrix Δ n f * bdMatrix Δ m n := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have h := boundary_pushC_of_isSimpAut Δ f hf hfaces m n v
    change (bdMatrix Δ m n).mulVec ((P4THIV.pushMatrix Δ m f).mulVec v) = (P4THIV.pushMatrix Δ n f).mulVec ((bdMatrix Δ m n).mulVec v) at h
    simpa only [Matrix.mulVec_mulVec] using h
  have h : (bdC Δ m n).comp (pushMapC Δ m f) = (pushMapC Δ n f).comp (bdC Δ m n) := by
    change ((bdMatrix Δ m n).map (Int.castRingHom ℂ)).mulVecLin.comp ((P4THIV.pushMatrix Δ m f).map (Int.castRingHom ℂ)).mulVecLin =
      ((P4THIV.pushMatrix Δ n f).map (Int.castRingHom ℂ)).mulVecLin.comp ((bdMatrix Δ m n).map (Int.castRingHom ℂ)).mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, ← Matrix.map_mul, hZ]
  exact LinearMap.congr_fun h x

end Push

/-! ## 3. The sum over a cyclic group and an inverting involution -/

theorem cyclic_sum {A : Type*} [Ring A] {b s : A} {L : ℕ} (hb : b ^ L = 1) (hs : b * s * b = s) :
    b * (∑ j ∈ range L, b ^ j) = ∑ j ∈ range L, b ^ j ∧ (∑ j ∈ range L, b ^ j) * b = ∑ j ∈ range L, b ^ j ∧
      s * (∑ j ∈ range L, b ^ j) = (∑ j ∈ range L, b ^ j) * s := by
  have h1 : b * (∑ j ∈ range L, b ^ j) = ∑ j ∈ range L, b ^ j := by
    have h := mul_geom_sum b L
    rw [hb, sub_self, sub_mul, one_mul, sub_eq_zero] at h
    exact h
  have h2 : (∑ j ∈ range L, b ^ j) * b = ∑ j ∈ range L, b ^ j := by
    have h := geom_sum_mul b L
    rw [hb, sub_self, mul_sub, mul_one, sub_eq_zero] at h
    exact h
  have h3 : ∀ j, b ^ j * s * b ^ j = s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc b ^ (j + 1) * s * b ^ (j + 1) = b ^ j * b * s * (b * b ^ j) := by rw [← pow_succ, ← pow_succ']
        _ = b ^ j * (b * s * b) * b ^ j := by simp only [mul_assoc]
        _ = s := by rw [hs, ih]
  have h4 : ∀ j ≤ L, s * b ^ j = b ^ (L - j) * s := by
    intro j hj
    calc s * b ^ j = b ^ (L - j) * (b ^ j * s * b ^ j) := by
          rw [mul_assoc (b ^ j), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj, hb, one_mul]
      _ = _ := by rw [h3]
  refine ⟨h1, h2, ?_⟩
  have h5 : ∑ j ∈ range L, b ^ (L - j) = ∑ j ∈ range L, b ^ j := by
    have h := Finset.sum_range_reflect (fun j => b ^ (j + 1)) L
    calc ∑ j ∈ range L, b ^ (L - j) = ∑ j ∈ range L, b ^ (L - 1 - j + 1) :=
          Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_range.1 hj
            congr 1; omega
      _ = ∑ j ∈ range L, b ^ (j + 1) := h
      _ = b * ∑ j ∈ range L, b ^ j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_succ' b j
      _ = _ := h1
  rw [Finset.mul_sum, ← h5, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => h4 j (Finset.mem_range.1 hj).le

/-! ## 4. The vector of a free rotation orbit of clusters -/

section Orbit

variable (Q : CoxFactor)

local notation "X" => cpf Q.cs Q.chi
local notation "k₀" => dim (cpf Q.cs Q.chi)
local notation "FT" => faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))
local notation "AR" => pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi)
local notation "AS" => pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi)

theorem dim_eq : k₀ = (Fintype.card Q.B : ℤ) - 1 := by
  obtain ⟨_, hd⟩ := CPFS.unitProof_CPFS.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi
  change F1.dim X + 1 = (Fintype.card Q.B : ℤ) at hd
  exact eq_sub_iff_add_eq.mpr hd

theorem hfc : ∀ s ∈ X, s ⊆ verts X := F56.Base.cpf_face_verts Q

theorem sx_aut : IsSimpAut X (Sx Q.chi) := F56.Base.fx_isSimpAut Q Refl.S

/-- Every top face is `(C, w)` for a cluster `C`, its set of labels. -/
theorem top_form (s : FT) : ∃ w : Q.G, clusterOf s ∈ P6V.clusters Q.chi ∧ P6V.cfacet Q.chi (clusterOf s) w = s.1 := by
  obtain ⟨C, hC, w, h⟩ := top_cfacet (by rw [← dim_eq Q]; exact s.2)
  have hc : clusterOf s = C := by unfold clusterOf; rw [← h, cfacet_root]
  exact ⟨w, hc ▸ hC, hc ▸ h⟩

theorem cfacet_top {C : Finset (Q.B →₀ ℝ)} (hC : C ∈ P6V.clusters Q.chi) (w : Q.G) : P6V.cfacet Q.chi C w ∈ faces X k₀ := by
  rw [dim_eq Q]; exact cfacet_mem_top hC w

/-- Two top faces with the same labels are in one orbit of `W`. -/
theorem same_orbit {s t : FT} (h : clusterOf s = clusterOf t) : ∃ u : Q.G, t.1 = s.1.image (act Q.cs u) := by
  obtain ⟨w, _, hs⟩ := top_form Q s
  obtain ⟨z, _, ht⟩ := top_form Q t
  refine ⟨z * w⁻¹, ?_⟩
  rw [← hs, act_cfacet, inv_mul_cancel_right, ← ht, h]

theorem clusterOf_act {s t : FT} {u : Q.G} (h : t.1 = s.1.image (act Q.cs u)) : clusterOf t = clusterOf s := by
  unfold clusterOf
  rw [h, Finset.image_image]
  rfl

theorem clusterOf_rx {s t : FT} (h : t.1 = s.1.image (Rx Q.chi)) : clusterOf t = (clusterOf s).image (Rphi Q.chi) := by
  unfold clusterOf
  rw [h, Finset.image_image, Finset.image_image]
  rfl

theorem clusterOf_sx {s t : FT} (h : t.1 = s.1.image (Sx Q.chi)) : clusterOf t = (clusterOf s).image (Sphi Q.chi) := by
  unfold clusterOf
  rw [h, Finset.image_image, Finset.image_image]
  rfl

/-- The action on the top chains is a homomorphism. -/
theorem wAct_mul (u w : Q.G) : wAct Q (u * w) = wAct Q u * wAct Q w := by
  unfold wAct
  rw [← push_comp (hfc Q) (F52.Shared.act_isSimpAut Q u) (F52.Shared.act_isSimpAut Q w)]
  exact push_congr (hfc Q) _ fun v _ => F52.Shared.act_mul Q.cs u w v

theorem ar_comm (w : Q.G) : AR * wAct Q w = wAct Q w * AR :=
  push_commutes_act Q w (F56.Rot.rx_isSimpAut Q) fun _ hv => F52.Shared.rx_act Q w hv

theorem as_comm (w : Q.G) : AS * wAct Q w = wAct Q w * AS :=
  push_commutes_act Q w (sx_aut Q) fun _ hv => F52.Shared.sx_act Q w hv

theorem as_sq : AS * AS = 1 := by
  rw [← push_comp (hfc Q) (sx_aut Q) (sx_aut Q), ← push_id X k₀]
  exact push_congr (hfc Q) _ fun v hv => F52.Shared.sx_sx Q hv

theorem ar_as_ar : AR * AS * AR = AS := by
  have hR := F56.Rot.rx_isSimpAut Q
  have hS := sx_aut Q
  rw [mul_assoc, ← push_comp (hfc Q) hS hR, ← push_comp (hfc Q) hR (F56.Rot.isSimpAut_comp X _ _ hS hR)]
  exact push_congr (hfc Q) _ fun v hv => F56.Dih.rx_sx_rx Q hv

theorem ar_pow (j : ℕ) : AR ^ j = pushMapC X k₀ ((Rx Q.chi)^[j]) := by
  induction j with
  | zero => rw [pow_zero, Function.iterate_zero, push_id]
  | succ j ih =>
    rw [pow_succ, ih, Function.iterate_succ,
      push_comp (hfc Q) (F56.Rot.iterate_rx_isSimpAut Q j) (F56.Rot.rx_isSimpAut Q)]

theorem ar_period : AR ^ (Q.chi.order + 2) = 1 := by
  rw [ar_pow, ← push_id X k₀]
  exact push_congr (hfc Q) _ fun v hv => F52.Shared.rx_period Q hv

/-- A chain on which `W` acts by the sign character is a top cycle. -/
theorem sign_cycle (hn : 2 ≤ Fintype.card Q.B) {x : FT → ℂ} (hx : ∀ w : Q.G, wAct Q w x = ((eps Q.cs w : ℤ) : ℂ) • x) :
    bdC X k₀ (k₀ - 1) x = 0 := by
  funext τ
  have hτ := F1.Glue.mem_faces_iff.1 τ.2
  obtain ⟨E, hE, z, hEz⟩ := cpf_iff.1 hτ.1
  have hcard : E.card + 1 = Fintype.card Q.B := by
    have h := hτ.2
    rw [← hEz, cfacet_card, dim_eq Q] at h
    omega
  obtain ⟨D, hD, D', _, _, hDD⟩ := ridge_clusters hE hcard
  have hED : E ⊆ D := hDD ▸ Finset.inter_subset_left
  obtain ⟨a, ha, haE⟩ : ∃ a ∈ D, a ∉ E := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (show D ⊆ E from h)
    rw [(cluster_iff.1 hD).2] at h1
    omega
  have he : D.erase a = E := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact fun b hb => Finset.mem_erase.2 ⟨fun h => haE (h ▸ hb), hED hb⟩
    · rw [Finset.card_erase_of_mem ha, (cluster_iff.1 hD).2]; omega
  obtain ⟨t, ht, hfix⟩ := ridge_reflection hD ha he
  have htE := (hfix t).2 (Or.inr rfl)
  let u : Q.G := z * t * z⁻¹
  have hu : eps Q.cs u = -1 := by
    change eps Q.cs (z * t * z⁻¹) = -1
    rw [map_mul, map_mul, eps_reflection Q.cs ht, map_inv, mul_comm (eps Q.cs z), mul_assoc, mul_inv_cancel, mul_one]
  have hid : ∀ v ∈ τ.1, act Q.cs u v = id v := by
    intro v hv
    rw [← hEz] at hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    rw [act_vtx]
    change P6V.vtx Q.chi (z * t * z⁻¹ * z) b = P6V.vtx Q.chi z b
    rw [inv_mul_cancel_right]
    unfold P6V.vtx
    rw [F16.Glue.geometricRepresentation_mul_apply, htE b hb]
  have hU := F52.Shared.act_isSimpAut Q u
  have himg : τ.1 = τ.1.image (act Q.cs u) := by
    rw [Finset.image_congr hid, Finset.image_id]
  have hsgn : P4THIV.isgn (act Q.cs u) τ.1 = 1 := by
    rw [orientation_agrees hid]
    have hnone (a b : CPFVtx Q.B) : ¬ (a < b ∧ b < a) := fun h => lt_asymm h.1 h.2
    simp [P4THIV.isgn, hnone]
  have h1 := push_apply (hfc Q) hU (bdC X k₀ (k₀ - 1) x) himg
  rw [← bdC_push (hfc Q) hU, hsgn] at h1
  have h2 : pushMapC X k₀ (act Q.cs u) x = ((eps Q.cs u : ℤ) : ℂ) • x := hx u
  rw [h2, hu, map_smul, Pi.smul_apply, smul_eq_mul] at h1
  push_cast at h1
  rw [neg_one_mul, one_mul] at h1
  exact self_eq_neg.1 h1.symm

open Classical in
/-- **The vector of a free rotation orbit.** Let the rotation move the cluster `C₀` in `h + 2` different places, let `S C₀` be one of them,
and let `η = (-1)^(n+1)` have `η^(h+2) = 1`. Then a vector `v ≠ 0` of `U⁺` or of `U⁻`, on which `W` acts by the sign character, lives
exactly on the facets over the orbit of `C₀`. -/
theorem exists_vector (hn : 2 ≤ Fintype.card Q.B) {C₀ : Finset (Q.B →₀ ℝ)} (hC₀ : C₀ ∈ P6V.clusters Q.chi) (m : ℕ)
    (hS : C₀.image (Sphi Q.chi) = C₀.image ((Rphi Q.chi)^[m]))
    (hR : ∀ j, 0 < j → j < Q.chi.order + 2 → C₀.image ((Rphi Q.chi)^[j]) ≠ C₀)
    (hη : ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) ^ (Q.chi.order + 2) = 1) :
    ∃ v : FT → ℂ, (v ∈ Uplus Q ∨ v ∈ Uminus Q) ∧ (∀ w : Q.G, wAct Q w v = ((eps Q.cs w : ℤ) : ℂ) • v) ∧
      ∀ s : FT, v s ≠ 0 ↔ ∃ j, clusterOf s = C₀.image ((Rphi Q.chi)^[j]) := by
  let _ : Fintype Q.G := Fintype.ofFinite Q.G
  set η : ℂ := (-1 : ℂ) ^ (Fintype.card Q.B + 1) with hηd
  set L := Q.chi.order + 2 with hL
  have hη2 : η * η = 1 := by rw [hηd, ← mul_pow]; norm_num
  have hη0 : η ≠ 0 := fun h => by rw [h, mul_zero] at hη2; exact zero_ne_one hη2
  let σ₀ : FT := ⟨P6V.cfacet Q.chi C₀ 1, cfacet_top Q hC₀ 1⟩
  have hσ₀ : clusterOf σ₀ = C₀ := cfacet_root C₀ 1
  let δ : FT → ℂ := Pi.single σ₀ 1
  let E : FT → ℂ := ∑ w : Q.G, ((eps Q.cs w : ℤ) : ℂ) • wAct Q w δ
  have hepsm : ∀ u w : Q.G, ((eps Q.cs (u * w) : ℤ) : ℂ) = ((eps Q.cs u : ℤ) : ℂ) * ((eps Q.cs w : ℤ) : ℂ) := by
    intro u w; rw [map_mul]; push_cast; rfl
  have hepss : ∀ u : Q.G, ((eps Q.cs u : ℤ) : ℂ) * ((eps Q.cs u : ℤ) : ℂ) = 1 := by
    intro u
    rcases Int.units_eq_one_or (eps Q.cs u) with h | h <;> rw [h] <;> norm_num
  have hEact : ∀ u : Q.G, wAct Q u E = ((eps Q.cs u : ℤ) : ℂ) • E := by
    intro u
    change wAct Q u (∑ w : Q.G, _) = _ • ∑ w : Q.G, _
    rw [map_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft u) (fun w => ((eps Q.cs u : ℤ) : ℂ) • ((eps Q.cs w : ℤ) : ℂ) • wAct Q w δ)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, Equiv.coe_mulLeft, wAct_mul, hepsm, smul_smul, ← mul_assoc, hepss, one_mul]
    rfl
  have hEsupp : ∀ s : FT, E s ≠ 0 → clusterOf s = C₀ := by
    intro s hs
    by_contra hne
    refine hs ?_
    change (∑ w : Q.G, ((eps Q.cs w : ℤ) : ℂ) • wAct Q w δ) s = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨r, hr⟩ := exists_pre (hfc Q) (F52.Shared.act_isSimpAut Q w) s
    have h := push_apply (hfc Q) (F52.Shared.act_isSimpAut Q w) δ hr
    change wAct Q w δ s = _ at h
    have hrs : r ≠ σ₀ := fun h' => hne (by rw [clusterOf_act Q hr, h', hσ₀])
    rw [Pi.smul_apply, h, show δ r = 0 from Pi.single_eq_of_ne hrs 1, mul_zero, smul_zero]
  have hE1 : E σ₀ = 1 := by
    change (∑ w : Q.G, ((eps Q.cs w : ℤ) : ℂ) • wAct Q w δ) σ₀ = 1
    rw [Finset.sum_apply, Finset.sum_eq_single (1 : Q.G)]
    · have h1 : wAct Q 1 = 1 := by
        unfold wAct
        rw [← push_id X k₀]
        exact push_congr (hfc Q) _ fun v _ => F52.Shared.act_one Q.cs v
      rw [h1, map_one]
      simp [δ]
    · intro w _ hw
      obtain ⟨r, hr⟩ := exists_pre (hfc Q) (F52.Shared.act_isSimpAut Q w) σ₀
      have h := push_apply (hfc Q) (F52.Shared.act_isSimpAut Q w) δ hr
      change wAct Q w δ σ₀ = _ at h
      have hrs : r ≠ σ₀ := by
        intro h'
        rw [h'] at hr
        have hr' : P6V.cfacet Q.chi C₀ 1 = (P6V.cfacet Q.chi C₀ 1).image (act Q.cs w) := hr
        rw [act_cfacet, mul_one] at hr'
        exact hw (cfacet_inj Q.irr hC₀ hr').2.symm
      rw [Pi.smul_apply, h, show δ r = 0 from Pi.single_eq_of_ne hrs 1, mul_zero, smul_zero]
    · simp
  -- the operator
  let b : Module.End ℂ (FT → ℂ) := η • AR
  have hbL : b ^ L = 1 := by
    change (η • AR) ^ L = 1
    rw [smul_pow, hη, one_smul, ar_period]
  have hbs : b * AS * b = AS := by
    change (η • AR) * AS * (η • AR) = AS
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hη2, one_smul, ar_as_ar]
  obtain ⟨hP1, hP2, hP3⟩ := cyclic_sum hbL hbs
  set P : Module.End ℂ (FT → ℂ) := ∑ j ∈ range L, b ^ j with hPd
  let v : FT → ℂ := P E
  have hbv : b v = v := by
    change (b * P) E = P E
    rw [hP1]
  have hRv : AR v = η • v := by
    have h : η • AR v = v := hbv
    calc AR v = (η * η) • AR v := by rw [hη2, one_smul]
      _ = η • v := by rw [← smul_smul, h]
  have hbw : ∀ w : Q.G, ∀ j : ℕ, wAct Q w * b ^ j = b ^ j * wAct Q w := by
    intro w j
    have h : Commute (wAct Q w) b := by
      change wAct Q w * (η • AR) = (η • AR) * wAct Q w
      rw [mul_smul_comm, smul_mul_assoc, ar_comm]
    exact h.pow_right j
  have hvw : ∀ w : Q.G, wAct Q w v = ((eps Q.cs w : ℤ) : ℂ) • v := by
    intro w
    have h : wAct Q w * P = P * wAct Q w := by
      rw [hPd, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => hbw w j
    change (wAct Q w * P) E = _ • P E
    rw [h]
    change P (wAct Q w E) = _
    rw [hEact, map_smul]
  -- the reflection
  have hSv : AS v = v ∨ AS v = -v := by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, AS v = c • v := by
      let σS : FT := ⟨σ₀.1.image (Sx Q.chi), image_mem (hfc Q) (sx_aut Q) σ₀⟩
      let σR : FT := ⟨σ₀.1.image ((Rx Q.chi)^[m]), image_mem (hfc Q) (F56.Rot.iterate_rx_isSimpAut Q m) σ₀⟩
      have hcl : clusterOf σR = clusterOf σS := by
        rw [clusterOf_sx Q (s := σ₀) (t := σS) rfl, hσ₀, hS]
        unfold clusterOf
        rw [Finset.image_image]
        have : (CPFVtx.root ∘ (Rx Q.chi)^[m] : CPFVtx Q.B → _) = (Rphi Q.chi)^[m] ∘ CPFVtx.root :=
          funext fun v => F52.Shared.rx_iter_root Q m v
        rw [this, ← Finset.image_image]
        congr 1
      obtain ⟨u, hu⟩ := same_orbit Q hcl
      have e1 := push_single (hfc Q) (sx_aut Q) (s := σ₀) (t := σS) rfl
      have e2 := push_single (hfc Q) (F56.Rot.iterate_rx_isSimpAut Q m) (s := σ₀) (t := σR) rfl
      have e3 := push_single (hfc Q) (F52.Shared.act_isSimpAut Q u) hu
      obtain ⟨d, hd⟩ : ∃ d : ℂ, AS δ = d • wAct Q u ((AR ^ m) δ) := by
        have h2 := isgn_ne ((Rx Q.chi)^[m]) σ₀.1
        have h3 := isgn_ne (act Q.cs u) σR.1
        refine ⟨((P4THIV.isgn (Sx Q.chi) σ₀.1 : ℤ) : ℂ) * ((P4THIV.isgn (act Q.cs u) σR.1 : ℤ) : ℂ)⁻¹ *
          ((P4THIV.isgn ((Rx Q.chi)^[m]) σ₀.1 : ℤ) : ℂ)⁻¹, ?_⟩
        rw [ar_pow]
        change AS (Pi.single σ₀ 1) = _ • pushMapC X k₀ (act Q.cs u) (pushMapC X k₀ ((Rx Q.chi)^[m]) (Pi.single σ₀ 1))
        rw [e1, e2, map_smul, e3, smul_smul, smul_smul]
        congr 1
        field_simp
      have hRm : ∀ w : Q.G, wAct Q w * AR ^ m = AR ^ m * wAct Q w := fun w =>
        (show Commute (wAct Q w) AR from (ar_comm Q w).symm).pow_right m
      have hSE : AS E = (d * ((eps Q.cs u : ℤ) : ℂ)) • (AR ^ m) E := by
        have h1 : AS E = d • ∑ w : Q.G, ((eps Q.cs w : ℤ) : ℂ) • (AR ^ m) (wAct Q (w * u) δ) := by
          change AS (∑ w : Q.G, _) = _
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [map_smul]
          have h2 : AS (wAct Q w δ) = wAct Q w (AS δ) := LinearMap.congr_fun (as_comm Q w) δ
          have h3 : wAct Q w (wAct Q u ((AR ^ m) δ)) = (AR ^ m) (wAct Q (w * u) δ) := by
            rw [wAct_mul]
            change (wAct Q w * (wAct Q u * AR ^ m)) δ = (AR ^ m * (wAct Q w * wAct Q u)) δ
            rw [hRm u, ← mul_assoc, hRm w, mul_assoc]
          rw [h2, hd, map_smul, h3, smul_comm]
        rw [h1, mul_smul]
        congr 1
        change _ = _ • (AR ^ m) (∑ w : Q.G, _)
        rw [map_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight u) (fun w => ((eps Q.cs u : ℤ) : ℂ) • (AR ^ m) (((eps Q.cs w : ℤ) : ℂ) • wAct Q w δ))]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Equiv.coe_mulRight, map_smul, smul_smul, hepsm, mul_comm (((eps Q.cs w : ℤ) : ℂ)), ← mul_assoc, hepss, one_mul]
      have hPm : ∀ j : ℕ, P * AR ^ j = η ^ j • P := by
        intro j
        have h1 : P * b ^ j = P := by
          induction j with
          | zero => rw [pow_zero, mul_one]
          | succ j ih => rw [pow_succ, ← mul_assoc, ih, hP2]
        have h2 : AR ^ j = η ^ j • b ^ j := by
          change _ = η ^ j • (η • AR) ^ j
          rw [smul_pow, smul_smul, ← mul_pow, hη2, one_pow, one_smul]
        rw [h2, mul_smul_comm, h1]
      refine ⟨(d * ((eps Q.cs u : ℤ) : ℂ)) * η ^ m, ?_⟩
      change (AS * P) E = _ • P E
      rw [hP3]
      change P (AS E) = _
      rw [hSE, map_smul]
      change _ • (P * AR ^ m) E = _
      rw [hPm]
      change _ • η ^ m • P E = _
      rw [smul_smul]
    have h1 : AS (AS v) = v := LinearMap.congr_fun (as_sq Q) v
    rw [hc, map_smul, hc, smul_smul] at h1
    by_cases hv0 : v = 0
    · left; rw [hc, hv0, smul_zero]
    · have h2 : c * c = 1 := by
        have h3 : (c * c - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hv0)
      rcases mul_self_eq_one_iff.1 h2 with h | h
      · left; rw [hc, h, one_smul]
      · right; rw [hc, h, neg_one_smul]
  -- the support
  have hpow : ∀ (j : ℕ) (s : FT), (b ^ j) E s ≠ 0 → clusterOf s = C₀.image ((Rphi Q.chi)^[j]) := by
    intro j
    induction j with
    | zero => intro s hs; rw [Function.iterate_zero, Finset.image_id]; exact hEsupp s hs
    | succ j ih =>
      intro s hs
      obtain ⟨r, hr⟩ := exists_pre (hfc Q) (F56.Rot.rx_isSimpAut Q) s
      have h := push_apply (hfc Q) (F56.Rot.rx_isSimpAut Q) ((b ^ j) E) hr
      have h' : (b ^ (j + 1)) E s = η * AR ((b ^ j) E) s := by rw [pow_succ']; rfl
      rw [h', h] at hs
      have h0 : (b ^ j) E r ≠ 0 := fun h0 => hs (by rw [h0, mul_zero, mul_zero])
      rw [clusterOf_rx Q hr, ih r h0, Finset.image_image, Function.iterate_succ']
  have hvs : ∀ s, v s = ∑ j ∈ range L, (b ^ j) E s := by
    intro s
    change (∑ j ∈ range L, b ^ j) E s = _
    rw [LinearMap.sum_apply, Finset.sum_apply]
  have hv1 : v σ₀ = 1 := by
    rw [hvs, Finset.sum_eq_single 0]
    · rw [pow_zero]; exact hE1
    · intro j hj hj0
      by_contra h
      exact hR j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj) ((hpow j σ₀ h).symm.trans hσ₀)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hrot : ∀ j : ℕ, ∃ s : FT, clusterOf s = C₀.image ((Rphi Q.chi)^[j]) ∧ v s ≠ 0 := by
    intro j
    induction j with
    | zero => exact ⟨σ₀, by rw [hσ₀, Function.iterate_zero, Finset.image_id], by rw [hv1]; exact one_ne_zero⟩
    | succ j ih =>
      obtain ⟨s, h1, h2⟩ := ih
      refine ⟨⟨s.1.image (Rx Q.chi), image_mem (hfc Q) (F56.Rot.rx_isSimpAut Q) s⟩, ?_, ?_⟩
      · rw [clusterOf_rx Q (s := s) rfl, h1, Finset.image_image, Function.iterate_succ']
      · exact fun h => h2 ((eig_zero (hfc Q) (F56.Rot.rx_isSimpAut Q) hη0 hRv rfl).1 h)
  have hall : v ∈ Uall Q := by
    refine Submodule.mem_inf.2 ⟨sign_cycle Q hn hvw, ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact hRv
  refine ⟨v, ?_, hvw, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rcases hSv with h | h
    · left
      refine Submodule.mem_inf.2 ⟨hall, ?_⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact h
    · right
      refine Submodule.mem_inf.2 ⟨hall, ?_⟩
      rw [LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg]
      exact h
  · rw [hvs] at hs
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact ⟨j, hpow j s hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨r, h1, h2⟩ := hrot j
    obtain ⟨u, hu⟩ := same_orbit Q (h1.trans hj.symm)
    have he : ((eps Q.cs u : ℤ) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one (hepss u)
    exact fun h => h2 ((eig_zero (hfc Q) (F52.Shared.act_isSimpAut Q u) he (hvw u) hu).1 h)

/-! ## 5. The two flags cannot be matched with one index -/

theorem mem_Uall {x : FT → ℂ} (h : x ∈ Uall Q) :
    bdC X k₀ (k₀ - 1) x = 0 ∧ AR x = ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • x := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 h
  refine ⟨h1, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
  exact h2

theorem mem_plus {x : FT → ℂ} (h : x ∈ Uplus Q) : x ∈ Uall Q ∧ AS x = x := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 h
  refine ⟨h1, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
  exact h2

theorem mem_minus {x : FT → ℂ} (h : x ∈ Uminus Q) : x ∈ Uall Q ∧ AS x = -x := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 h
  refine ⟨h1, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg] at h2
  exact h2

theorem eps_ne (u : Q.G) : ((eps Q.cs u : ℤ) : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or (eps Q.cs u) with h | h <;> rw [h] <;> norm_num

/-- A vector of the opposite sign vanishes on the facets over the orbit of `C₀`. -/
theorem opposite_zero {C₀ : Finset (Q.B →₀ ℝ)} (m : ℕ) (hS : C₀.image (Sphi Q.chi) = C₀.image ((Rphi Q.chi)^[m]))
    {v y : FT → ℂ} {c : ℂ} (hc : c ≠ 0) (hv : AR v = ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • v)
    (hvw : ∀ w : Q.G, wAct Q w v = ((eps Q.cs w : ℤ) : ℂ) • v) (hSv : AS v = c • v)
    (hvF : ∀ s : FT, (∃ j, clusterOf s = C₀.image ((Rphi Q.chi)^[j])) → v s ≠ 0)
    (hy : AR y = ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • y) (hyw : ∀ w : Q.G, wAct Q w y = ((eps Q.cs w : ℤ) : ℂ) • y)
    (hSy : AS y = (-c) • y) (hC₀ : C₀ ∈ P6V.clusters Q.chi) :
    ∀ s : FT, (∃ j, clusterOf s = C₀.image ((Rphi Q.chi)^[j])) → y s = 0 := by
  have hη : ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  let σ₀ : FT := ⟨P6V.cfacet Q.chi C₀ 1, cfacet_top Q hC₀ 1⟩
  have hσ₀ : clusterOf σ₀ = C₀ := cfacet_root C₀ 1
  -- a vector with the two rules is zero on the orbit as soon as it is zero at one facet of the orbit
  have key : ∀ z : FT → ℂ, AR z = ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • z → (∀ w : Q.G, wAct Q w z = ((eps Q.cs w : ℤ) : ℂ) • z) →
      ∀ (j : ℕ) (s : FT), clusterOf s = C₀.image ((Rphi Q.chi)^[j]) → (z s = 0 ↔ z σ₀ = 0) := by
    intro z hz hzw j
    induction j with
    | zero =>
      intro s hs
      rw [Function.iterate_zero, Finset.image_id] at hs
      obtain ⟨u, hu⟩ := same_orbit Q (hσ₀.trans hs.symm)
      exact eig_zero (hfc Q) (F52.Shared.act_isSimpAut Q u) (eps_ne Q u) (hzw u) hu
    | succ j ih =>
      intro s hs
      obtain ⟨r, hr⟩ : ∃ r : FT, clusterOf r = C₀.image ((Rphi Q.chi)^[j]) := by
        refine ⟨⟨σ₀.1.image ((Rx Q.chi)^[j]), image_mem (hfc Q) (F56.Rot.iterate_rx_isSimpAut Q j) σ₀⟩, ?_⟩
        rw [← hσ₀]
        unfold clusterOf
        rw [Finset.image_image, Finset.image_image]
        congr 1
        funext v
        exact F52.Shared.rx_iter_root Q j v
      let t : FT := ⟨r.1.image (Rx Q.chi), image_mem (hfc Q) (F56.Rot.rx_isSimpAut Q) r⟩
      have ht : clusterOf t = clusterOf s := by
        rw [clusterOf_rx Q (s := r) (t := t) rfl, hr, hs, Finset.image_image, Function.iterate_succ']
      obtain ⟨u, hu⟩ := same_orbit Q ht
      rw [eig_zero (hfc Q) (F52.Shared.act_isSimpAut Q u) (eps_ne Q u) (hzw u) hu,
        eig_zero (hfc Q) (F56.Rot.rx_isSimpAut Q) hη hz (s := r) (t := t) rfl, ih r hr]
  have hv0 : v σ₀ ≠ 0 := hvF σ₀ ⟨0, by rw [hσ₀, Function.iterate_zero, Finset.image_id]⟩
  set t : ℂ := y σ₀ / v σ₀ with ht
  let z : FT → ℂ := y - t • v
  have hz1 : AR z = ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • z := by
    change AR (y - t • v) = _ • (y - t • v)
    rw [map_sub, map_smul, hy, hv, smul_sub, smul_comm t]
  have hz2 : ∀ w : Q.G, wAct Q w z = ((eps Q.cs w : ℤ) : ℂ) • z := by
    intro w
    change wAct Q w (y - t • v) = _ • (y - t • v)
    rw [map_sub, map_smul, hyw, hvw, smul_sub, smul_comm t]
  have hz0 : z σ₀ = 0 := by
    change y σ₀ - t * v σ₀ = 0
    rw [ht, div_mul_cancel₀ _ hv0, sub_self]
  let σS : FT := ⟨σ₀.1.image (Sx Q.chi), image_mem (hfc Q) (sx_aut Q) σ₀⟩
  have hσS : clusterOf σS = C₀.image ((Rphi Q.chi)^[m]) := by
    rw [clusterOf_sx Q (s := σ₀) (t := σS) rfl, hσ₀, hS]
  have hzS : z σS = 0 := (key z hz1 hz2 m σS hσS).2 hz0
  have hvS : v σS ≠ 0 := hvF σS ⟨m, hσS⟩
  have h1 : AS z σS = 0 := by
    rw [push_apply (hfc Q) (sx_aut Q) z (s := σ₀) (t := σS) rfl, hz0, mul_zero]
  have h2 : AS z = (-c) • y - (t * c) • v := by
    change AS (y - t • v) = _
    rw [map_sub, map_smul, hSy, hSv, smul_smul]
  rw [h2] at h1
  change -c * y σS - t * c * v σS = 0 at h1
  change y σS - t * v σS = 0 at hzS
  have h3 : y σS = 0 := by
    have : c * (2 * y σS) = 0 := by linear_combination (-1 : ℂ) * h1 + c * hzS
    simpa [hc] using this
  intro s hs
  obtain ⟨j, hj⟩ := hs
  exact (key y hy hyw j s hj).2 ((key y hy hyw m σS hσS).1 h3)

/-- **The criterion.** If the rotation moves a cluster `C₀` in `h + 2` different places, one of them is `S C₀`, and
`((-1)^(n+1))^(h+2) = 1`, then one block index is not enough, for every numbering of the clusters. -/
theorem not_oneIndex (hn : 2 ≤ Fintype.card Q.B) {C₀ : Finset (Q.B →₀ ℝ)} (hC₀ : C₀ ∈ P6V.clusters Q.chi) (m : ℕ)
    (hS : C₀.image (Sphi Q.chi) = C₀.image ((Rphi Q.chi)^[m]))
    (hR : ∀ j, 0 < j → j < Q.chi.order + 2 → C₀.image ((Rphi Q.chi)^[j]) ≠ C₀)
    (hη : ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) ^ (Q.chi.order + 2) = 1)
    (rk : Finset (Q.B →₀ ℝ) → ℕ) (hrk : Set.InjOn rk (P6V.clusters Q.chi)) : ¬ OneIndex Q rk := by
  classical
  rintro ⟨e, he, hflag⟩
  obtain ⟨v, hpm, hvw, hsupp⟩ := exists_vector Q hn hC₀ m hS hR hη
  -- the last cluster of the orbit
  let σ₀ : FT := ⟨P6V.cfacet Q.chi C₀ 1, cfacet_top Q hC₀ 1⟩
  have hσ₀ : clusterOf σ₀ = C₀ := cfacet_root C₀ 1
  let F : Finset FT := Finset.univ.filter fun s => ∃ j, clusterOf s = C₀.image ((Rphi Q.chi)^[j])
  have hF : F.Nonempty := ⟨σ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [hσ₀, Function.iterate_zero, Finset.image_id]⟩⟩
  obtain ⟨σ, hσF, hmax⟩ := Finset.exists_max_image F (fun s => rk (clusterOf s)) hF
  have hσ := (Finset.mem_filter.1 hσF).2
  have hvp : ∀ s : FT, rk (clusterOf σ) + 1 ≤ rk (clusterOf s) → v s = 0 := by
    intro s hs
    by_contra h
    have := hmax s (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsupp s).1 h⟩)
    omega
  -- an image of `v` that vanishes on the orbit enters one step earlier than `v`
  have final : ∀ y : FT → ℂ, y ∈ Uall Q → v ∈ Uall Q → (∀ s : FT, (∃ j, clusterOf s = C₀.image ((Rphi Q.chi)^[j])) → y s = 0) →
      (∀ k, v ∈ prefixZ Q rk k ↔ y ∈ prefixZ Q rk k) → False := by
    intro y hy hv h0 hk
    have h1 : v ∈ prefixZ Q rk (rk (clusterOf σ) + 1) := Submodule.mem_inf.2 ⟨(mem_Uall Q hv).1, hvp⟩
    have h2 := (Submodule.mem_inf.1 ((hk _).1 h1)).2
    have h3 : y ∈ prefixZ Q rk (rk (clusterOf σ)) := by
      refine Submodule.mem_inf.2 ⟨(mem_Uall Q hy).1, fun s hs => ?_⟩
      rcases Nat.eq_or_lt_of_le hs with h | h
      · obtain ⟨_, hc1, _⟩ := top_form Q s
        obtain ⟨_, hc2, _⟩ := top_form Q σ
        have := hrk hc2 hc1 h
        exact h0 s (this ▸ hσ)
      · exact h2 s h
    have h4 := (Submodule.mem_inf.1 ((hk _).2 h3)).2 σ le_rfl
    exact (hsupp σ).2 hσ h4
  rcases hpm with hv | hv
  · obtain ⟨hv1, hv2⟩ := mem_plus Q hv
    let y : Uminus Q := e ⟨v, hv⟩
    obtain ⟨hy1, hy2⟩ := mem_minus Q y.2
    have hyw : ∀ w : Q.G, wAct Q w y.1 = ((eps Q.cs w : ℤ) : ℂ) • y.1 := by
      intro w
      have hx : wAct Q w v ∈ Uplus Q := by rw [hvw]; exact Submodule.smul_mem _ _ hv
      rw [he w ⟨v, hv⟩ hx]
      have : (⟨wAct Q w v, hx⟩ : Uplus Q) = ((eps Q.cs w : ℤ) : ℂ) • ⟨v, hv⟩ := Subtype.ext (hvw w)
      rw [this, map_smul]
      rfl
    exact final y.1 hy1 hv1 (opposite_zero Q m hS (c := 1) one_ne_zero (mem_Uall Q hv1).2 hvw (by rw [one_smul, hv2]) (fun s => (hsupp s).2)
      (mem_Uall Q hy1).2 hyw (by rw [neg_one_smul, hy2]) hC₀) fun k => hflag k ⟨v, hv⟩
  · obtain ⟨hv1, hv2⟩ := mem_minus Q hv
    let y : Uplus Q := e.symm ⟨v, hv⟩
    have hey : e y = ⟨v, hv⟩ := e.apply_symm_apply _
    obtain ⟨hy1, hy2⟩ := mem_plus Q y.2
    have hyw : ∀ w : Q.G, wAct Q w y.1 = ((eps Q.cs w : ℤ) : ℂ) • y.1 := by
      intro w
      have hx : wAct Q w y.1 ∈ Uplus Q := (P7P59.unitProof_P7P59.1 Q hn).1.1 w y.1 y.2
      have h1 := he w y hx
      rw [hey] at h1
      have h2 : e ⟨wAct Q w y.1, hx⟩ = e (((eps Q.cs w : ℤ) : ℂ) • y) := by
        apply Subtype.ext
        rw [← h1, map_smul, hey]
        exact hvw w
      exact congrArg Subtype.val (e.injective h2)
    refine final y.1 hy1 hv1 (opposite_zero Q m hS (c := -1) (by norm_num) (mem_Uall Q hv1).2 hvw (by rw [neg_one_smul, hv2]) (fun s => (hsupp s).2)
      (mem_Uall Q hy1).2 hyw (by rw [neg_neg, one_smul, hy2]) hC₀) fun k => ?_
    have h := hflag k y
    rw [hey] at h
    exact h.symm

end Orbit

/-! ## 6. Integer codes for the vectors of `A_3` -/

abbrev Code := Fin 3 → ℤ

/-- The simple root of the node `k`. -/
def sr (k : Fin 3) : Code := fun j => if k = j then 1 else 0

/-- The simple reflection of the node `k`. -/
def rf (k : Fin 3) (v : Code) : Code :=
  match k with
  | 0 => ![v 1 - v 0, v 1, v 2]
  | 1 => ![v 0, v 0 + v 2 - v 1, v 2]
  | 2 => ![v 0, v 1, v 1 - v 2]

/-- The colour of a node: `b` at the two ends, the other colour in the middle. -/
def cl (b : Bool) (k : Fin 3) : Bool := if k = 1 then !b else b

/-- The product of the simple reflections of the colour `c`. -/
def pr (b c : Bool) (v : Code) : Code := if c = b then rf 0 (rf 2 v) else rf 1 v

/-- The rotation on codes. -/
def rotc (b : Bool) (v : Code) : Code :=
  if ∃ k, cl b k = false ∧ v = sr k then -v else if ∃ k, cl b k = true ∧ v = -sr k then -v else pr b true (pr b false v)

/-- The reflection `S` on codes. -/
def refc (b : Bool) (v : Code) : Code :=
  if ∃ k, cl b k = false ∧ v = -sr k then v
  else if ∃ k, cl b k = true ∧ (v = sr k ∨ v = -sr k) then -v else pr b true v

/-- The cluster `{-α_0, -α_1, α_2}`. -/
def c0 : Finset Code := {-sr 0, -sr 1, sr 2}

theorem codes_rot : ∀ b : Bool, ∀ j : Fin 6, 0 < j.val → c0.image ((rotc b)^[j.val]) ≠ c0 := by decide

theorem codes_ref : ∀ b : Bool, ∃ m : Fin 6, c0.image (refc b) = c0.image ((rotc b)^[m.val]) := by decide

theorem codes_compat : ∀ b : Bool, ∀ x ∈ c0, ∀ y ∈ c0, x ≠ y → ∃ k : Fin 6, ∃ i : Fin 3,
    (rotc b)^[k.val] x = -sr i ∧ ((rotc b)^[k.val] y) i = 0 := by decide

theorem codes_card : c0.card = 3 := by decide

section A3

variable (Q : CoxFactor) (e : Q.B ≃ Fin 3)

/-- The vector of a code. -/
noncomputable def dec (v : Code) : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (v (e i) : ℝ)

theorem dec_apply (v : Code) (i : Q.B) : dec Q e v i = (v (e i) : ℝ) := rfl

theorem dec_inj : Function.Injective (dec Q e) := by
  intro a b h
  funext k
  have h1 := DFunLike.congr_fun h (e.symm k)
  simpa [dec_apply] using h1

theorem dec_neg (v : Code) : dec Q e (-v) = -dec Q e v := by ext i; simp [dec_apply]

theorem dec_sr (k : Fin 3) : dec Q e (sr k) = simpleRoot (e.symm k) := by
  ext i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  by_cases h : k = j <;> simp [dec_apply, sr, simpleRoot, h]

variable (hM : ∀ i j, Q.M (e.symm i) (e.symm j) = _root_.CoxeterMatrix.A 3 i j)

include hM in
theorem rf_dec (k : Fin 3) (v : Code) :
    CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple (e.symm k)) (dec Q e v) = dec Q e (rf k v) := by
  classical
  have hf : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (e.symm k)) (dec Q e v) =
      ∑ j : Fin 3, (v j : ℝ) * -Real.cos (Real.pi / (_root_.CoxeterMatrix.A 3 k j : ℝ)) := by
    unfold F16.CoxeterMatrix.geometricForm simpleRoot
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    rw [← e.symm.sum_comp]
    simp only [hM, smul_eq_mul, dec_apply, Equiv.apply_symm_apply]
  ext i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  rw [Glue.geometricRepresentation_simple_apply, hf]
  fin_cases k <;> fin_cases j <;>
    norm_num [dec_apply, simpleRoot, Finsupp.single_apply, rf, Fin.sum_univ_three, _root_.CoxeterMatrix.A, Matrix.of_apply,
      Real.cos_pi_div_three, Real.cos_pi_div_two] <;> ring

include hM in
/-- The two ends have one colour and the middle node has the other. -/
theorem colours : ∀ k, Q.chi.colour (e.symm k) = cl (Q.chi.colour (e.symm 0)) k := by
  have h1 : Q.chi.colour (e.symm 0) ≠ Q.chi.colour (e.symm 1) := by
    intro h
    have h' := Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi (i := e.symm 0) (j := e.symm 1) (by simp) h
    rw [hM] at h'
    revert h'; decide
  have h2 : Q.chi.colour (e.symm 2) ≠ Q.chi.colour (e.symm 1) := by
    intro h
    have h' := Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi (i := e.symm 2) (j := e.symm 1) (by simp) h
    rw [hM] at h'
    revert h'; decide
  intro k
  fin_cases k
  · rfl
  · change Q.chi.colour (e.symm 1) = !Q.chi.colour (e.symm 0)
    revert h1; cases Q.chi.colour (e.symm 0) <;> cases Q.chi.colour (e.symm 1) <;> simp
  · change Q.chi.colour (e.symm 2) = Q.chi.colour (e.symm 0)
    revert h1 h2; cases Q.chi.colour (e.symm 0) <;> cases Q.chi.colour (e.symm 1) <;> cases Q.chi.colour (e.symm 2) <;> simp

include hM in
theorem pr_dec (c : Bool) (v : Code) :
    CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod c) (dec Q e v) = dec Q e (pr (Q.chi.colour (e.symm 0)) c v) := by
  classical
  have hcol := colours Q e hM
  set b := Q.chi.colour (e.symm 0) with hb
  by_cases hc : c = b
  · have ht : univ.filter (fun i => Q.chi.colour i = c) = {e.symm 0, e.symm 2} := by
      ext i; obtain ⟨k, rfl⟩ := e.symm.surjective i
      rw [Finset.mem_filter, hcol k, hc]
      fin_cases k <;> simp [cl]
    have hne : e.symm 0 ∉ ({e.symm 2} : Finset Q.B) := by simp
    have pt : Q.chi.prod c = Q.cs.simple (e.symm 0) * Q.cs.simple (e.symm 2) :=
      (Finset.noncommProd_congr (g := Q.cs.simple) ht (fun _ _ => rfl) _).trans
        ((noncommProd_insert_of_notMem _ _ _ _ hne).trans (by rw [noncommProd_singleton]))
    rw [pt, Glue.geometricRepresentation_mul_apply, rf_dec Q e hM, rf_dec Q e hM]
    unfold pr
    rw [ite_eq_left hc]
  · have ht : univ.filter (fun i => Q.chi.colour i = c) = {e.symm 1} := by
      ext i; obtain ⟨k, rfl⟩ := e.symm.surjective i
      rw [Finset.mem_filter, hcol k]
      revert hc
      fin_cases k <;> cases b <;> cases c <;> simp [cl]
    have pt : Q.chi.prod c = Q.cs.simple (e.symm 1) :=
      (Finset.noncommProd_congr (g := Q.cs.simple) ht (fun _ _ => rfl) _).trans (noncommProd_singleton _ _)
    rw [pt, rf_dec Q e hM]
    unfold pr
    rw [ite_eq_right hc]

include hM in
theorem pos_iff (a : Code) (c : Bool) :
    (∃ i, Q.chi.colour i = c ∧ dec Q e a = simpleRoot i) ↔ ∃ k, cl (Q.chi.colour (e.symm 0)) k = c ∧ a = sr k := by
  rw [e.exists_congr_left]
  simp only [← dec_sr Q e, (dec_inj Q e).eq_iff]
  exact exists_congr fun k => by rw [colours Q e hM k]

include hM in
theorem neg_iff (a : Code) (c : Bool) :
    (∃ i, Q.chi.colour i = c ∧ dec Q e a = -simpleRoot i) ↔ ∃ k, cl (Q.chi.colour (e.symm 0)) k = c ∧ a = -sr k := by
  rw [e.exists_congr_left]
  simp only [← dec_sr Q e, ← dec_neg, (dec_inj Q e).eq_iff]
  exact exists_congr fun k => by rw [colours Q e hM k]

include hM in
theorem rot_dec (a : Code) : Rphi Q.chi (dec Q e a) = dec Q e (rotc (Q.chi.colour (e.symm 0)) a) := by
  classical
  simp only [Rphi, rotc, pos_iff Q e hM, neg_iff Q e hM]
  split_ifs <;> first
    | exact (dec_neg ..).symm
    | rw [Glue.geometricRepresentation_mul_apply, pr_dec Q e hM, pr_dec Q e hM]

include hM in
theorem ref_dec (a : Code) : Sphi Q.chi (dec Q e a) = dec Q e (refc (Q.chi.colour (e.symm 0)) a) := by
  classical
  have he : (∃ i, Q.chi.colour i = true ∧ (dec Q e a = simpleRoot i ∨ dec Q e a = -simpleRoot i)) ↔
      ∃ k, cl (Q.chi.colour (e.symm 0)) k = true ∧ (a = sr k ∨ a = -sr k) := by
    rw [e.exists_congr_left]
    simp only [← dec_sr Q e, ← dec_neg, (dec_inj Q e).eq_iff]
    exact exists_congr fun k => by rw [colours Q e hM k]
  simp only [Sphi, refc, he, neg_iff Q e hM]
  split_ifs <;> first
    | rfl
    | exact (dec_neg ..).symm
    | rw [pr_dec Q e hM]

include hM in
theorem iter_dec (j : ℕ) (a : Code) :
    (Rphi Q.chi)^[j] (dec Q e a) = dec Q e ((rotc (Q.chi.colour (e.symm 0)))^[j] a) := by
  have hs : Function.Semiconj (dec Q e) (rotc (Q.chi.colour (e.symm 0))) (Rphi Q.chi) := fun x => (rot_dec Q e hM x).symm
  exact (hs.iterate_right j a).symm

theorem codes_cox : ∀ b : Bool, (∀ k, (fun v => pr b true (pr b false v))^[4] (sr k) = sr k) ∧
    (fun v => pr b true (pr b false v))^[2] (sr 0) ≠ sr 0 := by decide

include hM in
theorem order_eq : Q.chi.order = 4 := by
  let x : Q.G := Q.chi.prod true * Q.chi.prod false
  let g : Code → Code := fun v => pr (Q.chi.colour (e.symm 0)) true (pr (Q.chi.colour (e.symm 0)) false v)
  have hx : ∀ (j : ℕ) (v : Code), CoxeterSystem.geometricRepresentation Q.cs (x ^ j) (dec Q e v) = dec Q e (g^[j] v) := by
    intro j
    induction j with
    | zero => intro v; rw [pow_zero, Glue.geometricRepresentation_one_apply]; rfl
    | succ j ih =>
      intro v
      rw [pow_succ, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, pr_dec Q e hM, pr_dec Q e hM, ih,
        Function.iterate_succ_apply]
  obtain ⟨h4, h2⟩ := codes_cox (Q.chi.colour (e.symm 0))
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) ?_ ?_
  · exact h
  · intro h'
    have h1 := hx 2 (sr 0)
    rw [show x ^ 2 = 1 from h', Glue.geometricRepresentation_one_apply] at h1
    exact h2 (dec_inj Q e h1).symm
  · apply Glue.geometricRepresentation_injective Q.cs
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    have h1 := hx 4 (sr k)
    rw [h4 k, dec_sr] at h1
    change CoxeterSystem.geometricRepresentation Q.cs (x ^ 4) (simpleRoot (e.symm k)) =
      CoxeterSystem.geometricRepresentation Q.cs 1 (simpleRoot (e.symm k))
    rw [h1, Glue.geometricRepresentation_one_apply]

include hM in
/-- The cluster `{-α_0, -α_1, α_2}`. -/
theorem c0_cluster : c0.image (dec Q e) ∈ P6V.clusters Q.chi := by
  classical
  refine cluster_iff.2 ⟨(CpfApi.mem_gammaC_iff _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    rw [CpfApi.mem_aPos]
    simp only [c0, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · right; exact ⟨e.symm 0, by rw [dec_neg, dec_sr]⟩
    · right; exact ⟨e.symm 1, by rw [dec_neg, dec_sr]⟩
    · left
      rw [dec_sr]
      refine ⟨Glue.simpleRoot_mem_roots Q.cs _, fun i => ?_⟩
      unfold simpleRoot
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num
  · intro a ha b hb hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨k, i, h1, h2⟩ := codes_compat (Q.chi.colour (e.symm 0)) v hv w hw fun h => hne (congrArg _ h)
    refine ⟨k.val, e.symm i, ?_, ?_⟩
    · rw [iter_dec Q e hM, h1, dec_neg, dec_sr]
    · rw [iter_dec Q e hM, dec_apply, Equiv.apply_symm_apply, h2, Int.cast_zero]
  · rw [Finset.card_image_of_injective _ (dec_inj Q e), codes_card, Fintype.card_congr e, Fintype.card_fin]

include hM in
theorem a3 (rk : Finset (Q.B →₀ ℝ) → ℕ) (hrk : Set.InjOn rk (P6V.clusters Q.chi)) : ¬ OneIndex Q rk := by
  classical
  have hcard : Fintype.card Q.B = 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hit : ∀ j : ℕ, (c0.image (dec Q e)).image ((Rphi Q.chi)^[j]) =
      (c0.image ((rotc (Q.chi.colour (e.symm 0)))^[j])).image (dec Q e) := by
    intro j
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => iter_dec Q e hM j v
  obtain ⟨m, hm⟩ := codes_ref (Q.chi.colour (e.symm 0))
  refine not_oneIndex Q (by omega) (c0_cluster Q e hM) m.val ?_ ?_ ?_ rk hrk
  · rw [hit, ← hm, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => ref_dec Q e hM v
  · intro j h1 h2 h
    rw [order_eq Q e hM] at h2
    rw [hit] at h
    exact codes_rot _ ⟨j, h2⟩ h1 (Finset.image_injective (dec_inj Q e) h)
  · rw [hcard]; norm_num

end A3

/-- The nine labels of `A_3`. -/
def labs : Finset Code := {![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,1,1], ![-1,0,0], ![0,-1,0], ![0,0,-1]}

/-- Four times the point `x_a` of the label `a`. -/
def ptc (b : Bool) (v : Code) : Code :=
  let x : Code := ![3 * v 0 - 2 * v 1 + v 2, 2 * v 0 + 2 * v 2, v 0 - 2 * v 1 + 3 * v 2]
  if b then x else -(rf 0 (rf 2 (rf 1 x)))

theorem codes_pt : ∀ b : Bool, ∀ v ∈ labs, ptc b v - pr b true (pr b false (ptc b v)) = 4 • v := by decide

theorem codes_labs : ∀ b : Bool, (∀ v ∈ labs, rotc b v ∈ labs) ∧ (∀ v ∈ labs, (rotc b)^[6] v = v) ∧
    ∀ k, sr k ∈ labs ∧ -sr k ∈ labs := by decide

theorem codes_nostable : ∀ b : Bool, ∀ F ∈ labs.powerset, F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ k : Fin 6, ∃ i : Fin 3, (rotc b)^[k.val] x = -sr i ∧ ((rotc b)^[k.val] y) i = 0) →
    ¬ ∀ x ∈ F, ∀ k : Fin 3, ∃ y ∈ F, rf k (ptc b x) = ptc b y ∨ rf k (ptc b x) = -ptc b y := by decide +kernel

section NoStable

variable (Q : CoxFactor) (e : Q.B ≃ Fin 3)
variable (hM : ∀ i j, Q.M (e.symm i) (e.symm j) = _root_.CoxeterMatrix.A 3 i j)

include hM in
/-- Every label of `A_3` has one of the nine codes. -/
theorem label_code {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : ∃ v ∈ labs, a = dec Q e v := by
  obtain ⟨hrot, _, hsr⟩ := codes_labs (Q.chi.colour (e.symm 0))
  have hit : ∀ (j : ℕ) (v : Code), v ∈ labs → (rotc (Q.chi.colour (e.symm 0)))^[j] v ∈ labs := by
    intro j
    induction j with
    | zero => exact fun v hv => hv
    | succ j ih => intro v hv; rw [Function.iterate_succ_apply]; exact ih _ (hrot v hv)
  obtain ⟨i, ⟨_, hai⟩, _⟩ := (F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi).2.1 a ha
  unfold lev at hai
  split_ifs at hai
  · obtain ⟨_, ⟨b, _, rfl⟩, rfl⟩ := hai
    obtain ⟨k, rfl⟩ := e.symm.surjective b
    exact ⟨_, hit _ _ (hsr k).2, by rw [← dec_sr, ← dec_neg, iter_dec Q e hM]⟩
  · obtain ⟨_, ⟨b, _, rfl⟩, rfl⟩ := hai
    obtain ⟨k, rfl⟩ := e.symm.surjective b
    exact ⟨_, hit _ _ (hsr k).1, by rw [← dec_sr, iter_dec Q e hM]⟩

theorem dec_smul4 (v : Code) : dec Q e (4 • v) = (4 : ℝ) • dec Q e v := by ext i; simp [dec_apply]

theorem dec_sub (v w : Code) : dec Q e (v - w) = dec Q e v - dec Q e w := by ext i; simp [dec_apply]

include hM in
theorem xv_code {v : Code} (hv : v ∈ labs) :
    xv Q.chi (dec Q e v) = (4 : ℝ)⁻¹ • dec Q e (ptc (Q.chi.colour (e.symm 0)) v) := by
  apply (F44.Bridge.xv_eq_iff ..).2
  rw [map_smul, Glue.geometricRepresentation_mul_apply, pr_dec Q e hM, pr_dec Q e hM, ← smul_sub, ← dec_sub,
    codes_pt _ v hv, dec_smul4, smul_smul]
  norm_num

include hM in
/-- A non-empty face of the parking complex of `A_3` has no `W`-stable set of lines. -/
theorem lines_not_stable {f : Finset (CPFVtx Q.B)} (hf : f ∈ cpf Q.cs Q.chi) (hne : f.Nonempty)
    (h : ∀ w : Q.G, ∀ v ∈ f, ∃ v' ∈ f, CoxeterSystem.geometricRepresentation Q.cs w v.pt = v'.pt ∨
      CoxeterSystem.geometricRepresentation Q.cs w v.pt = -v'.pt) : False := by
  classical
  obtain ⟨f₀, hf₀, u, hu⟩ := (CpfApi.mem_cpf_iff _ _ _).1 hf
  obtain ⟨hsub, hcomp⟩ := (CpfApi.mem_gammaC_iff _ _).1 hf₀
  set b := Q.chi.colour (e.symm 0) with hb
  let F : Finset Code := labs.filter fun v => dec Q e v ∈ f₀
  have hF : ∀ a ∈ f₀, ∃ v ∈ F, a = dec Q e v := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := label_code Q e hM (hsub ha)
    exact ⟨v, Finset.mem_filter.2 ⟨hv, ha⟩, rfl⟩
  have hv : ∀ x ∈ F, (⟨dec Q e x, CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi (dec Q e x))⟩ : CPFVtx Q.B) ∈ f := by
    intro x hx
    exact (hu _).2 ⟨_, (Finset.mem_filter.1 hx).2, rfl⟩
  refine codes_nostable b F (Finset.mem_powerset.2 (Finset.filter_subset _ _)) ?_ ?_ ?_
  · obtain ⟨v, hvf⟩ := hne
    obtain ⟨a, ha, _⟩ := (hu v).1 hvf
    obtain ⟨x, hx, _⟩ := hF a ha
    exact ⟨x, hx⟩
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨k, i, h1, h2⟩ := hcomp _ hx2 _ hy2 fun h => hxy (dec_inj Q e h)
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [iter_dec Q e hM, ← dec_sr, ← dec_neg] at h1
    rw [iter_dec Q e hM, dec_apply, Equiv.apply_symm_apply] at h2
    have p1 : Function.IsPeriodicPt (rotc b) 6 x := (codes_labs b).2.1 x hx1
    have p2 : Function.IsPeriodicPt (rotc b) 6 y := (codes_labs b).2.1 y hy1
    refine ⟨⟨k % 6, Nat.mod_lt _ (by norm_num)⟩, j, ?_, ?_⟩
    · change (rotc b)^[k % 6] x = _
      rw [p1.iterate_mod_apply]
      exact dec_inj Q e h1
    · change ((rotc b)^[k % 6] y) j = 0
      rw [p2.iterate_mod_apply]
      exact_mod_cast h2
  · intro x hx k
    obtain ⟨v', hv', hp⟩ := h (u * Q.cs.simple (e.symm k) * u⁻¹) _ (hv x hx)
    obtain ⟨a, ha, hav⟩ := (hu v').1 hv'
    obtain ⟨y, hy, hy'⟩ := hF a ha
    have hpt : v'.pt = CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a) := by rw [← hav]
    refine ⟨y, hy, ?_⟩
    have hx1 := (Finset.mem_filter.1 hx).1
    have hy1 := (Finset.mem_filter.1 hy).1
    have hinj := Glue.geometricRepresentation_apply_injective Q.cs u
    rw [hpt, hy'] at hp
    dsimp only at hp
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply,
      xv_code Q e hM hx1, xv_code Q e hM hy1, map_smul, rf_dec Q e hM, ← map_neg] at hp
    have h4' : Function.Injective fun z : Q.B →₀ ℝ => (4 : ℝ)⁻¹ • z := smul_right_injective _ (by norm_num)
    rcases hp with hp | hp
    · left; exact dec_inj Q e (h4' (hinj hp))
    · right
      have := hinj hp
      rw [← smul_neg, ← dec_neg] at this
      exact dec_inj Q e (h4' this)

theorem sx_pt {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Sx Q.chi v).pt = v.pt ∨ (Sx Q.chi v).pt = -v.pt := by
  classical
  rw [F44.sx_eq _ _ _ hv]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fx_pt (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Fx Q.chi F v).pt = v.pt ∨ (Fx Q.chi F v).pt = -v.pt := by
  cases F
  · exact sx_pt Q hv
  · change (Sx Q.chi (Rx Q.chi v)).pt = _ ∨ (Sx Q.chi (Rx Q.chi v)).pt = _
    rcases sx_pt Q (F56.Base.rx_mem_verts Q hv) with h | h <;> rw [h] <;> rcases F56.Rot.rx_pt Q hv with h' | h' <;> rw [h'] <;> simp

include hM in
/-- For every non-empty face `f` of the parking complex of `A_3` there is a `w` for which neither `S ∘ w` nor `SR ∘ w` maps a face of the
rotation orbit of `f` onto itself. -/
theorem exists_free {f : Finset (CPFVtx Q.B)} (hf : f ∈ cpf Q.cs Q.chi) (hne : f.Nonempty) :
    ∃ w : Q.G, ∀ (F : Refl) (j : ℕ), (f.image ((Rx Q.chi)^[j])).image (Tmap Q.chi F w) ≠ f.image ((Rx Q.chi)^[j]) := by
  classical
  by_contra hcon
  push Not at hcon
  refine lines_not_stable Q e hM hf hne fun w v hv => ?_
  obtain ⟨F, j, h⟩ := hcon w
  have hfv := F56.Base.cpf_face_verts Q f hf
  have h1 : Tmap Q.chi F w ((Rx Q.chi)^[j] v) ∈ f.image ((Rx Q.chi)^[j]) := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)
  obtain ⟨v', hv', he⟩ := Finset.mem_image.1 h1
  refine ⟨v', hv', ?_⟩
  have hR := F56.Base.iterate_rx_mem_verts Q j (hfv hv)
  have e1 := F56.Rot.iterate_rx_pt Q j (hfv hv')
  have e2 := fx_pt Q F (F56.Base.act_mem_verts Q w hR)
  have e3 := F56.Rot.iterate_rx_pt Q j (hfv hv)
  have e4 : (act Q.cs w ((Rx Q.chi)^[j] v)).pt = CoxeterSystem.geometricRepresentation Q.cs w ((Rx Q.chi)^[j] v).pt := rfl
  have e5 : ((Rx Q.chi)^[j] v').pt = (Fx Q.chi F (act Q.cs w ((Rx Q.chi)^[j] v))).pt := congrArg CPFVtx.pt he
  rw [e4] at e2
  rcases e3 with e3 | e3 <;> rw [e3] at e2 <;> rcases e1 with e1 | e1 <;> rw [e5] at e1 <;> rcases e2 with e2 | e2 <;>
    rw [e2] at e1 <;> (try simp only [map_neg, neg_neg] at e1) <;> first
      | exact Or.inl e1
      | exact Or.inr e1
      | exact Or.inl (neg_injective e1)
      | exact Or.inr (neg_eq_iff_eq_neg.1 e1)

include hM in
/-- No rotation orbit of non-empty faces of the parking complex of `A_3` is stable under `W`. -/
theorem no_stable_orbit {f : Finset (CPFVtx Q.B)} (hf : f ∈ cpf Q.cs Q.chi) (hne : f.Nonempty) :
    ¬ ∀ w : Q.G, ∃ j : ℕ, f.image (act Q.cs w) = f.image ((Rx Q.chi)^[j]) := by
  intro h
  refine lines_not_stable Q e hM hf hne fun w v hv => ?_
  obtain ⟨j, hj⟩ := h w
  have h1 : act Q.cs w v ∈ f.image ((Rx Q.chi)^[j]) := hj ▸ Finset.mem_image_of_mem _ hv
  obtain ⟨v', hv', he⟩ := Finset.mem_image.1 h1
  refine ⟨v', hv', ?_⟩
  have e5 : ((Rx Q.chi)^[j] v').pt = CoxeterSystem.geometricRepresentation Q.cs w v.pt := congrArg CPFVtx.pt he
  rw [← e5]
  exact F56.Rot.iterate_rx_pt Q j (F56.Base.cpf_face_verts Q f hf hv')

end NoStable

end HXP7Q61CAux

namespace P7Q61C

open F16 F18

theorem unitProof_P7Q61C : UNIT_P7Q61C := fun Q e hM =>
  ⟨HXP7Q61CAux.a3 Q e hM, fun _ hf hne => HXP7Q61CAux.exists_free Q e hM hf hne, fun _ hf hne => HXP7Q61CAux.no_stable_orbit Q e hM hf hne⟩

end P7Q61C
