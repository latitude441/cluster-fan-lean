/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Faneqv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANEQK

open F1 F16 F74 F18 ROTCM FANIND

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- Theorem 6.3, second sentence of part (3), for `K_1` and `K_2` themselves. `Y` is the space of the fixed points of `D ⊂ W`, `w Y ⊂ Y`,
`d = dim (Y ∩ ker(w² - 1))`; `K_1 = KY … S w` and `K_2 = KY … SR w` are the orbit complexes of `S_1 w` and `S_2 w` on `CPF(W)_Y`. For each `i` there is ONE
isomorphism `e` from `H~_i(K_1; ℤ)` onto `H~^(d-2-i)(K_2; ℤ)` such that for every `u` in `W` with `u w = w u` and `u Y ⊂ Y`:
the map `O ↦ u O` of the atoms keeps the faces of `K_1` and of `K_2`; `u` keeps `Y ∩ ker(w² - 1)`, and its determinant there is an integer `δ = 1` or `-1`;
`U` is the map `[z] ↦ [u_* z]` that `u` induces on `H~_i(K_1)`, and `U'` is the map `[φ] ↦ [φ ∘ (u⁻¹)_*]` that `u` induces on `H~^(d-2-i)(K_2)`;
and `e ∘ U = δ • U' ∘ e`. `[s] ↦ ± [f s]`, with the sign of `f` on the ordered set `s`.

Source: Theorem 7.3(3) of "Cluster parking functions and the doubled cluster fan", the sentence on the elements that
commute with w, for the orbit complexes themselves.

Hand proof: Let d be the dimension of Y intersected with ker(w^2 - 1). The complexes K_1 and K_2 are isomorphic to the
subcomplexes of one simplicial sphere of dimension d - 1 on two complementary sets of vertices, by maps of the
vertices that commute with each u in W. For these subcomplexes the library has one duality isomorphism e' that serves
all u: the sphere has a top cycle with all coefficients 1 or -1, and each symmetry u of the fan multiplies this cycle
by the determinant of u on the space of the fan; this determinant agrees with delta = det(u on Y intersect ker(w^2 -
1)), and the duality commutes with u up to this sign. It remains to go back to K_1 and K_2. An injective map of the
vertices that maps one complex onto another gives an isomorphism of chain complexes, with a sign that records how the
order of the vertices changes. These signs multiply under composition, so the isomorphism commutes with the action of
u. The induced isomorphisms of homology and cohomology change e' into e, and the rule e U = delta U' e follows, since
delta^2 = 1. Since u is injective on orbits and keeps the subcomplexes of the fan, it keeps K_1 and K_2.

Fidelity: Same content as the printed sentence. "u commutes with w and keeps Y" is a condition on each u, and one
isomorphism serves all of them. The action on cohomology is by the inverse of u. The fixed space of the doubled map is
replaced by Y intersect ker(w^2 - 1), which has the same dimension; the determinant is taken there. -/
def UNIT_FANEQK : Prop :=
  ∀ (Q : CoxFactor) (D : Set Q.G) (w : Q.G),
    (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ fixSet Q.cs D) →
    ∀ K₁ K₂ : Finset (Finset (AtomOf (CPFVtx Q.B))), K₁ = KY Q.cs Q.chi D Refl.S w → K₂ = KY Q.cs Q.chi D Refl.SR w →
    ∀ i j : ℤ, j = (Module.finrank ℝ (sqFix Q.cs D w) : ℤ) - 2 - i →
      ∃ e : homology K₁ i ≃ₗ[ℤ] cohomology K₂ j, ∀ u : Q.G, u * w = w * u →
        (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
        (K₁.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K₁ ∧ K₂.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K₂) ∧
        ∃ hs : ∀ y ∈ sqFix Q.cs D w, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ sqFix Q.cs D w,
        ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ FANEQV.dt (sqFix Q.cs D w) (F16.CoxeterSystem.geometricRepresentation Q.cs u) hs = (δ : ℝ) ∧
        ∃ (U : homology K₁ i →ₗ[ℤ] homology K₁ i) (U' : cohomology K₂ j →ₗ[ℤ] cohomology K₂ j),
          (∀ z : LinearMap.ker (bd K₁ i (i - 1)), ∃ z' : LinearMap.ker (bd K₁ i (i - 1)),
            z'.1 = FANEQV.push K₁ i (P6KCONJ.atomAct Q.cs u) z.1 ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
          (∀ φ : LinearMap.ker (cobd K₂ j (j + 1)), ∃ φ' : LinearMap.ker (cobd K₂ j (j + 1)),
            φ'.1 = φ.1 ∘ₗ FANEQV.push K₂ j (P6KCONJ.atomAct Q.cs u⁻¹) ∧ U' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
          ∀ x, e (U x) = δ • U' (e x)

end FANEQK

/-! Part A: relabelling along an injective vertex map, with the action of a symmetry -/
namespace FANEQK
open F1
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance 100000] LinearOrder.toDecidableEq

section Quot
variable {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
variable (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (f' : A' →ₗ[ℤ] B') (g' : B' →ₗ[ℤ] C')

/-- a map of two "homology-shaped" quotients that is given on the cycles -/
theorem hl_map (α : A →ₗ[ℤ] A') (β : B →ₗ[ℤ] B') (γ : C →ₗ[ℤ] C') (hf : ∀ x, β (f x) = f' (α x)) (hg : ∀ y, γ (g y) = g' (β y)) :
    ∃ U : (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) →ₗ[ℤ] (LinearMap.ker g' ⧸ (LinearMap.range f').comap (LinearMap.ker g').subtype),
      ∀ y : LinearMap.ker g, ∃ y' : LinearMap.ker g', y'.1 = β y.1 ∧ U (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' := by
  have hk : ∀ y ∈ LinearMap.ker g, β y ∈ LinearMap.ker g' := fun y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [← hg, hy, map_zero]
  refine ⟨Submodule.mapQ _ _ (β.restrict hk) ?_, fun y => ⟨⟨β y.1, hk _ y.2⟩, rfl, rfl⟩⟩
  rintro ⟨y, hy⟩ ⟨x, hx⟩
  exact ⟨α x, by rw [← hf, hx]; rfl⟩

/-- the same for isomorphisms -/
theorem hl_equiv (α : A ≃ₗ[ℤ] A') (β : B ≃ₗ[ℤ] B') (γ : C ≃ₗ[ℤ] C') (hf : ∀ x, β (f x) = f' (α x)) (hg : ∀ y, γ (g y) = g' (β y)) :
    ∃ E : (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[ℤ] (LinearMap.ker g' ⧸ (LinearMap.range f').comap (LinearMap.ker g').subtype),
      ∀ (y : LinearMap.ker g) (y' : LinearMap.ker g'), y'.1 = β y.1 → E (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' := by
  obtain ⟨U, hU⟩ := hl_map f g f' g' α.toLinearMap β.toLinearMap γ.toLinearMap hf hg
  obtain ⟨U', hU'⟩ := hl_map f' g' f g α.symm.toLinearMap β.symm.toLinearMap γ.symm.toLinearMap
    (fun x => by change β.symm (f' x) = f (α.symm x); rw [LinearEquiv.symm_apply_eq, hf, LinearEquiv.apply_symm_apply])
    (fun x => by change γ.symm (g' x) = g (β.symm x); rw [LinearEquiv.symm_apply_eq, hg, LinearEquiv.apply_symm_apply])
  have h1 : ∀ x, U (U' x) = x := fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y', a, b⟩ := hU' y
    obtain ⟨y'', a', b'⟩ := hU y'
    rw [b, b']; congr 1; apply Subtype.ext; rw [a', a]; exact β.apply_symm_apply _
  have h2 : ∀ x, U' (U x) = x := fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y', a, b⟩ := hU y
    obtain ⟨y'', a', b'⟩ := hU' y'
    rw [b, b']; congr 1; apply Subtype.ext; rw [a', a]; exact β.symm_apply_apply _
  refine ⟨LinearEquiv.ofLinearMap U U' (LinearMap.ext h1) (LinearMap.ext h2), fun y y' h => ?_⟩
  obtain ⟨y'', a, b⟩ := hU y
  change U _ = _
  rw [b]; congr 1; exact Subtype.ext (a.trans h.symm)
end Quot

section Rel
variable {V V' V'' : Type} [LinearOrder V] [LinearOrder V'] [LinearOrder V'']

/-- the sign of a composite -/
theorem isg_comp (f : V → V') (g : V' → V'') : ∀ s : Finset V, Set.InjOn f s → Set.InjOn (g ∘ f) s → FANEQV.isg (g ∘ f) s = FANEQV.isg g (s.image f) * FANEQV.isg f s := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp [FANEQV.isg]
  | insert v s hv ih =>
    intro hf hg
    have hf' : Set.InjOn f s := hf.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hg' : Set.InjOn (g ∘ f) s := hg.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hne : ∀ y ∈ s, v ≠ y := fun y hy h => hv (h ▸ hy)
    have hfv : f v ∉ s.image f := fun h => by
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact hne y hy (hf (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) (Finset.mem_coe.2 (Finset.mem_insert_of_mem hy)) e.symm)
    rw [FANEQV.isg_insert _ hv, FANEQV.isg_insert _ hv, Finset.image_insert, FANEQV.isg_insert _ hfv, ih hf' hg', Finset.prod_image fun x hx y hy h => hf' hx hy h,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have n1 := hne y hy
    have n2 : f v ≠ f y := fun h => n1 (hf (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) (Finset.mem_coe.2 (Finset.mem_insert_of_mem hy)) h)
    have n3 : g (f v) ≠ g (f y) := fun h => n1 (hg (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) (Finset.mem_coe.2 (Finset.mem_insert_of_mem hy)) h)
    unfold FANEQV.rr
    simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne n1 with h | h <;> rcases lt_or_gt_of_ne n2 with h' | h' <;> rcases lt_or_gt_of_ne n3 with h'' | h'' <;>
      simp [h, h', h'', h.not_gt, h'.not_gt, h''.not_gt]

variable (f : V ↪ V') {K : Finset (Finset V)} {K' : Finset (Finset V')} (hK : K' = K.image (Finset.map f))

omit [LinearOrder V] in
include hK in
theorem mem_iff' (s : Finset V) : s.map f ∈ K' ↔ s ∈ K := by
  rw [hK, Finset.mem_image]
  exact ⟨fun ⟨t, ht, e⟩ => by rwa [← Finset.map_injective f e], fun h => ⟨s, h, rfl⟩⟩

omit [LinearOrder V] in
include hK in
theorem mem_fc' (n : ℤ) (s : Finset V) : s.map f ∈ faces K' n ↔ s ∈ faces K n := by
  unfold faces; rw [Finset.mem_filter, Finset.mem_filter, mem_iff' f hK, Finset.card_map]

/-- the bijection of the faces -/
noncomputable def fcE (n : ℤ) : faces K n ≃ faces K' n :=
  Equiv.ofBijective (fun s => ⟨s.1.map f, (mem_fc' f hK n s.1).2 s.2⟩) ⟨fun a b h => Subtype.ext (Finset.map_injective f (congrArg Subtype.val h)), fun t => by
    obtain ⟨s, -, e⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 hK t.1).1 (Finset.mem_filter.1 t.2).1)
    exact ⟨⟨s, (mem_fc' f hK n s).1 (by rw [e]; exact t.2)⟩, Subtype.ext e⟩⟩

theorem fcE_val (n : ℤ) (s : faces K n) : (fcE f hK n s).1 = s.1.map f := rfl

/-- the isomorphism of the chain groups, with the sign of `f` -/
noncomputable def T (n : ℤ) : Chains K' n ≃ₗ[ℤ] Chains K n where
  toFun c s := FANEQV.isg f s.1 * c (fcE f hK n s)
  invFun d t := FANEQV.isg f ((fcE f hK n).symm t).1 * d ((fcE f hK n).symm t)
  map_add' c d := by funext s; simp only [Pi.add_apply, mul_add]
  map_smul' r c := by funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv c := by funext t; simp only [Equiv.apply_symm_apply, ← mul_assoc, FANEQV.isg_sq, one_mul]
  right_inv d := by funext s; simp only [Equiv.symm_apply_apply, ← mul_assoc, FANEQV.isg_sq, one_mul]

theorem T_apply (n : ℤ) (c : Chains K' n) (s : faces K n) : T f hK n c s = FANEQV.isg f s.1 * c (fcE f hK n s) := rfl

theorem bdM (m n : ℤ) (t : faces K n) (s : faces K m) : FANEQV.isg f t.1 * bdMatrix K' m n (fcE f hK n t) (fcE f hK m s) = bdMatrix K m n t s * FANEQV.isg f s.1 := by
  unfold bdMatrix
  simp only [fcE_val]
  rw [Finset.sum_map, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [← Finset.map_erase, Finset.map_inj]
  split_ifs with h
  · have h1 := FANEQV.S1 f (t := s.1.erase v) (v := v) (Finset.notMem_erase v _) (fun x _ y _ e => f.injective e)
    rw [Finset.insert_erase hv, ← Finset.map_eq_image, h] at h1
    calc _ = FANEQV.isg f t.1 * (sign (s.1.map f) (f v) * FANEQV.isg f s.1) * FANEQV.isg f s.1 := by
          rw [mul_assoc, mul_assoc, FANEQV.isg_sq, mul_one]
      _ = sign s.1 v * FANEQV.isg f s.1 * (FANEQV.isg f t.1 * FANEQV.isg f t.1) := by rw [h1]; ring
      _ = _ := by rw [FANEQV.isg_sq, mul_one]
  · rw [zero_mul, mul_zero]

theorem bd_T (m n : ℤ) (c : Chains K' m) : bd K m n (T f hK m c) = T f hK n (bd K' m n c) := by
  funext t
  rw [T_apply, F4.RelChain.bd_apply_sum, F4.RelChain.bd_apply_sum, ← (fcE f hK m).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [T_apply, ← mul_assoc, ← mul_assoc, bdM]

end Rel

section Push
variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem push_fc {K : Finset (Finset V)} (g : V ↪ V) (hg : K = K.image (Finset.map g)) (n : ℤ) (z : Chains K n) (s : faces K n) :
    FANEQV.push K n g z (fcE g hg n s) = FANEQV.isg g s.1 * z s := by
  change ∑ r : faces K n, (if (r : Finset V).image g = (s.1.map g) then FANEQV.isg g (r : Finset V) else 0) * z r = _
  rw [Finset.sum_eq_single s]
  · rw [ite_eq_left (Finset.map_eq_image _ _).symm]
  · intro r _ hr
    rw [ite_eq_right, zero_mul]
    intro e
    rw [← Finset.map_eq_image] at e
    exact hr (Subtype.ext (Finset.map_injective g e))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem T_push {K : Finset (Finset V)} (g : V ↪ V) (hg : K = K.image (Finset.map g)) (n : ℤ) (z : Chains K n) : T g hg n (FANEQV.push K n g z) = z := by
  funext s; rw [T_apply, push_fc, ← mul_assoc, FANEQV.isg_sq, one_mul]

theorem bd_push {K : Finset (Finset V)} (g : V ↪ V) (hg : K = K.image (Finset.map g)) (m n : ℤ) (z : Chains K m) :
    FANEQV.push K n g (bd K m n z) = bd K m n (FANEQV.push K m g z) := by
  apply (T g hg n).injective
  rw [T_push, ← bd_T, T_push]

/-- the relabelling commutes with a symmetry -/
theorem T_nat (f : V ↪ V') {K : Finset (Finset V)} {K' : Finset (Finset V')} (hK : K' = K.image (Finset.map f)) (g : V ↪ V) (hg : K = K.image (Finset.map g))
    (g' : V' ↪ V') (hg' : K' = K'.image (Finset.map g')) (h : ∀ x, g' (f x) = f (g x)) (n : ℤ) (c : Chains K' n) :
    T f hK n (FANEQV.push K' n g' c) = FANEQV.push K n g (T f hK n c) := by
  funext t
  obtain ⟨s, rfl⟩ := (fcE g hg n).surjective t
  have e : fcE f hK n (fcE g hg n s) = fcE g' hg' n (fcE f hK n s) := Subtype.ext (by
    simp only [fcE_val]; ext x; simp only [Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨f y, ⟨y, hy, rfl⟩, h y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨g y, ⟨y, hy, rfl⟩, (h y).symm⟩)
  rw [push_fc, T_apply, T_apply, e, push_fc]
  have e2 : (g' ∘ f : V → V') = f ∘ g := funext h
  have c1 := isg_comp f g' s.1 (fun x _ y _ e => f.injective e) (fun x _ y _ e => f.injective (g'.injective e))
  have c2 := isg_comp g f s.1 (fun x _ y _ e => g.injective e) (fun x _ y _ e => g.injective (f.injective e))
  rw [e2, c2, ← Finset.map_eq_image, ← Finset.map_eq_image] at c1
  simp only [fcE_val]
  have q1 := FANEQV.isg_sq g s.1
  have q2 := FANEQV.isg_sq f s.1
  calc _ = (FANEQV.isg f (s.1.map g) * (FANEQV.isg g s.1 * FANEQV.isg g s.1)) * (FANEQV.isg g' (s.1.map f) * c (fcE f hK n s)) := by rw [q1, mul_one]
    _ = (FANEQV.isg f (s.1.map g) * FANEQV.isg g s.1) * FANEQV.isg g s.1 * (FANEQV.isg g' (s.1.map f) * c (fcE f hK n s)) := by ring
    _ = (FANEQV.isg g' (s.1.map f) * FANEQV.isg g' (s.1.map f)) * (FANEQV.isg g s.1 * (FANEQV.isg f s.1 * c (fcE f hK n s))) := by rw [c1]; ring
    _ = _ := by rw [FANEQV.isg_sq, one_mul]

/-- `g` on homology -/
theorem hom_act {K : Finset (Finset V)} (g : V ↪ V) (hg : K = K.image (Finset.map g)) (i : ℤ) : ∃ U : homology K i →ₗ[ℤ] homology K i,
    ∀ z : LinearMap.ker (bd K i (i - 1)), ∃ z' : LinearMap.ker (bd K i (i - 1)), z'.1 = FANEQV.push K i g z.1 ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  hl_map _ _ _ _ (FANEQV.push K (i + 1) g) (FANEQV.push K i g) (FANEQV.push K (i - 1) g) (fun x => bd_push g hg _ _ x) (fun x => bd_push g hg _ _ x)

/-- `g` on cohomology -/
theorem coh_act {K : Finset (Finset V)} (g : V ↪ V) (hg : K = K.image (Finset.map g)) (j : ℤ) : ∃ U : cohomology K j →ₗ[ℤ] cohomology K j,
    ∀ z : LinearMap.ker (cobd K j (j + 1)), ∃ z' : LinearMap.ker (cobd K j (j + 1)), z'.1 = z.1 ∘ₗ FANEQV.push K j g ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  hl_map _ _ _ _ (FANEQV.push K (j - 1) g).dualMap (FANEQV.push K j g).dualMap (FANEQV.push K (j + 1) g).dualMap
    (fun x => LinearMap.ext fun y => congrArg x (bd_push g hg _ _ y).symm) (fun x => LinearMap.ext fun y => congrArg x (bd_push g hg _ _ y).symm)

variable (f : V ↪ V') {K : Finset (Finset V)} {K' : Finset (Finset V')} (hK : K' = K.image (Finset.map f))

theorem hom_T (i : ℤ) : ∃ a : homology K' i ≃ₗ[ℤ] homology K i, ∀ (z : LinearMap.ker (bd K' i (i - 1))) (z' : LinearMap.ker (bd K i (i - 1))),
    z'.1 = T f hK i z.1 → a (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  hl_equiv _ _ _ _ (T f hK (i + 1)) (T f hK i) (T f hK (i - 1)) (fun x => (bd_T f hK _ _ x).symm) (fun x => (bd_T f hK _ _ x).symm)

theorem coh_T (j : ℤ) : ∃ b : cohomology K j ≃ₗ[ℤ] cohomology K' j, ∀ (z : LinearMap.ker (cobd K j (j + 1))) (z' : LinearMap.ker (cobd K' j (j + 1))),
    z'.1 = z.1 ∘ₗ (T f hK j).toLinearMap → b (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  hl_equiv _ _ _ _ (T f hK (j - 1)).dualMap (T f hK j).dualMap (T f hK (j + 1)).dualMap
    (fun x => LinearMap.ext fun y => congrArg x (bd_T f hK _ _ y)) (fun x => LinearMap.ext fun y => congrArg x (bd_T f hK _ _ y))

end Push

/-- `K₁'` and `K₂'` are the images of `K₁` and `K₂` under injective vertex maps `f₁` and `f₂`. An isomorphism of the cohomology of `K₂'` onto the homology of `K₁'` moves to
one isomorphism of the homology of `K₁` onto the cohomology of `K₂`, and each law "commutes with the symmetry up to `δ`" moves with it. -/
theorem transport {V₁ V₂ V' : Type} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V'] (f₁ : V₁ ↪ V') (f₂ : V₂ ↪ V') {K₁ : Finset (Finset V₁)} {K₂ : Finset (Finset V₂)}
    {K₁' K₂' : Finset (Finset V')} (h₁ : K₁' = K₁.image (Finset.map f₁)) (h₂ : K₂' = K₂.image (Finset.map f₂)) (i j : ℤ) (e' : cohomology K₂' j ≃+ homology K₁' i) :
    ∃ e : homology K₁ i ≃ₗ[ℤ] cohomology K₂ j, ∀ (g₁ : V₁ ↪ V₁) (g₂ : V₂ ↪ V₂) (g g' : V' ↪ V') (δ : ℤ), K₁ = K₁.image (Finset.map g₁) → K₂ = K₂.image (Finset.map g₂) →
      K₁' = K₁'.image (Finset.map g) → K₂' = K₂'.image (Finset.map g') → (∀ x, g (f₁ x) = f₁ (g₁ x)) → (∀ x, g' (f₂ x) = f₂ (g₂ x)) → δ * δ = 1 →
      (∀ (φ φ' : LinearMap.ker (cobd K₂' j (j + 1))) (z z' : LinearMap.ker (bd K₁' i (i - 1))), φ'.1 = φ.1 ∘ₗ FANEQV.push K₂' j g' → z'.1 = FANEQV.push K₁' i g z.1 →
        e' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z → e' (Submodule.Quotient.mk φ') = δ • Submodule.Quotient.mk z') →
      ∃ (U : homology K₁ i →ₗ[ℤ] homology K₁ i) (U' : cohomology K₂ j →ₗ[ℤ] cohomology K₂ j),
        (∀ z : LinearMap.ker (bd K₁ i (i - 1)), ∃ z' : LinearMap.ker (bd K₁ i (i - 1)), z'.1 = FANEQV.push K₁ i g₁ z.1 ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
        (∀ φ : LinearMap.ker (cobd K₂ j (j + 1)), ∃ φ' : LinearMap.ker (cobd K₂ j (j + 1)), φ'.1 = φ.1 ∘ₗ FANEQV.push K₂ j g₂ ∧ U' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
        ∀ x, e (U x) = δ • U' (e x) := by
  obtain ⟨a, ha⟩ := hom_T f₁ h₁ i
  obtain ⟨b, hb⟩ := coh_T f₂ h₂ j
  let e'' : cohomology K₂' j ≃ₗ[ℤ] homology K₁' i := { e' with map_smul' := fun r x => map_zsmul e' r x }
  refine ⟨a.symm.trans (e''.symm.trans b.symm), fun g₁ g₂ g g' δ k₁ k₂ k₁' k₂' n₁ n₂ hδ hE => ?_⟩
  obtain ⟨U, hU⟩ := hom_act g₁ k₁ i
  obtain ⟨U', hU'⟩ := coh_act g₂ k₂ j
  obtain ⟨G, hG⟩ := hom_act g k₁' i
  obtain ⟨G', hG'⟩ := coh_act g' k₂' j
  refine ⟨U, U', hU, hU', fun x => ?_⟩
  have A1 : ∀ y, a (G y) = U (a y) := fun y => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z₂, c1, c2⟩ := hG z
    have hz : T f₁ h₁ i z.1 ∈ LinearMap.ker (bd K₁ i (i - 1)) := by rw [LinearMap.mem_ker, bd_T, LinearMap.mem_ker.1 z.2, map_zero]
    obtain ⟨z₃, c3, c4⟩ := hU ⟨_, hz⟩
    rw [c2, ha z ⟨_, hz⟩ rfl, c4]
    exact ha _ _ (by rw [c3, c1]; exact (T_nat f₁ h₁ g₁ k₁ g k₁' n₁ i z.1).symm)
  have A2 : ∀ y, b (U' y) = G' (b y) := fun y => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨φ₂, c1, c2⟩ := hU' φ
    have hz : φ.1 ∘ₗ (T f₂ h₂ j).toLinearMap ∈ LinearMap.ker (cobd K₂' j (j + 1)) := by
      rw [LinearMap.mem_ker]; refine LinearMap.ext fun y => ?_
      change φ.1 (T f₂ h₂ j (bd K₂' (j + 1) j y)) = 0
      rw [← bd_T]; exact LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2) (T f₂ h₂ (j + 1) y)
    obtain ⟨φ₃, c3, c4⟩ := hG' ⟨_, hz⟩
    rw [c2, hb φ ⟨_, hz⟩ rfl, c4]
    refine hb _ _ ?_
    rw [c3, c1]
    refine LinearMap.ext fun y => congrArg φ.1 ?_
    exact T_nat f₂ h₂ g₂ k₂ g' k₂' n₂ j y
  have A3 : ∀ y, e'' (G' y) = δ • G (e'' y) := fun y => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e'' (Submodule.Quotient.mk φ))
    obtain ⟨φ₂, c1, c2⟩ := hG' φ
    obtain ⟨z₂, c3, c4⟩ := hG z
    rw [← hz, c2, c4]
    exact hE φ φ₂ z z₂ c1 c3 hz.symm
  change b.symm (e''.symm (a.symm (U x))) = δ • U' (b.symm (e''.symm (a.symm x)))
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq, map_smul, map_smul, A2, LinearEquiv.apply_symm_apply, A3, LinearEquiv.apply_symm_apply, smul_smul, hδ, one_smul,
    LinearEquiv.symm_apply_eq, A1, LinearEquiv.apply_symm_apply]

end FANEQK

namespace FANEQK

open F1 F16 F74 F18 ROTCM FANIND

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem unitProof_FANEQK : UNIT_FANEQK := by
  classical
  intro Q D w hw K₁ K₂ hK₁ hK₂ i j hj
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = TR Q.cs Q.chi ω k D {(0, true, w)} := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = induced Ψ (halfAtoms Ψ false) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = induced Ψ (halfAtoms Ψ true) := ⟨_, rfl⟩
  obtain ⟨⟨h1, h2⟩, hemb, hE⟩ := FANEQV.unitProof_FANEQV Q ω hω k hk D w hw Ψ hΨ L₁ L₂ hL₁ hL₂
  obtain ⟨-, -, h6⟩ := unitProof_FANIND.2 Q ω hω k hk D w hw
  rw [← hΨ] at h6
  rw [← hK₁] at h1
  rw [← hK₂] at h2
  obtain ⟨e', he'⟩ := hE i j hj
  obtain ⟨e, he⟩ := transport (F74.RowIso.atomEmb false) (F74.RowIso.atomEmb true) h1 h2 i j e'
  -- the symmetries as injective maps of the atoms
  let gx : Q.G → AtomOf (XiVtx Q.B) ↪ AtomOf (XiVtx Q.B) := fun u => (L90SPH.atomPerm Q.cs u).toEmbedding
  have hgx : ∀ u x, gx u x = L90SPH.xiAtomAct Q.cs u x := fun _ _ => rfl
  let gc : Q.G → AtomOf (CPFVtx Q.B) ↪ AtomOf (CPFVtx Q.B) := fun u => ⟨P6KCONJ.atomAct Q.cs u, fun x y h => by
    apply (F74.RowIso.atomEmb false).injective
    apply (gx u).injective
    rw [hgx, hgx, hemb, hemb]
    exact congrArg _ h⟩
  have hgc : ∀ u b x, gx u (F74.RowIso.atomEmb b x) = F74.RowIso.atomEmb b (gc u x) := fun u b x => hemb b u x
  -- they keep the two subcomplexes of the fan
  have ex : ∀ u, u * w = w * u → (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
      ∀ b, induced Ψ (halfAtoms Ψ b) = (induced Ψ (halfAtoms Ψ b)).image (Finset.map (gx u)) := fun u hu hY b => by
    obtain ⟨-, -, a3, a4, -⟩ := h6 u hu hY
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) (by rw [Finset.card_image_of_injective _ (Finset.map_injective _)])).symm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s1, s2⟩ := FANEQV.mem_ind.1 hs
    rw [Finset.map_eq_image]
    refine FANEQV.mem_ind.2 ⟨?_, ?_⟩
    · have := Finset.mem_image_of_mem (Finset.image (L90SPH.xiAtomAct Q.cs u)) s1
      rw [a3] at this
      convert this
      all_goals rfl
    · have := Finset.image_subset_image (f := L90SPH.xiAtomAct Q.cs u) s2
      rw [a4 b] at this
      convert this
      all_goals rfl
  -- and the two orbit complexes
  have ec : ∀ (u : Q.G) (b : Bool) (K : Finset (Finset (AtomOf (CPFVtx Q.B)))) (L : Finset (Finset (AtomOf (XiVtx Q.B)))), L = K.image (Finset.map (F74.RowIso.atomEmb b)) →
      L = L.image (Finset.map (gx u)) → K = K.image (Finset.map (gc u)) := fun u b K L hL hLu => by
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) (by rw [Finset.card_image_of_injective _ (Finset.map_injective _)])).symm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have m1 : (s.map (F74.RowIso.atomEmb b)).map (gx u) ∈ L := by
      rw [hLu]; refine Finset.mem_image_of_mem _ ?_
      rw [hL]; exact Finset.mem_image_of_mem _ hs
    have m2 : (s.map (F74.RowIso.atomEmb b)).map (gx u) = (s.map (gc u)).map (F74.RowIso.atomEmb b) := by
      rw [Finset.map_map, Finset.map_map]; congr 1; ext1 x; exact hgc u b x
    rw [m2] at m1
    exact (mem_iff' _ hL _).1 m1
  refine ⟨e, fun u hu hY => ?_⟩
  have hu' : u⁻¹ * w = w * u⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_inv_cancel_right]
  have x1 := ex u hu hY false
  have x2 := ex u hu hY true
  have x3 := ex u⁻¹ hu' (inv_flat Q D hY) true
  rw [← hL₁] at x1
  rw [← hL₂] at x2 x3
  have c1 := ec u false _ _ h1 x1
  have c2 := ec u true _ _ h2 x2
  have c3 := ec u⁻¹ true _ _ h2 x3
  obtain ⟨hs, δ, hδ, hδd, -, -, hrel⟩ := he' u hu hY
  have im : ∀ K : Finset (Finset (AtomOf (CPFVtx Q.B))), K = K.image (Finset.map (gc u)) → K.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K := fun K h => by
    conv_rhs => rw [h]
    refine Finset.image_congr fun s _ => ?_
    rw [Finset.map_eq_image]; rfl
  exact ⟨⟨im _ c1, im _ c2⟩, hs, δ, hδ, hδd, he (gc u) (gc u⁻¹) (gx u) (gx u⁻¹) δ c1 c3 x1 x3 (hgc u false) (hgc u⁻¹ true) (by rcases hδ with h | h <;> rw [h] <;> norm_num) hrel⟩

end FANEQK
