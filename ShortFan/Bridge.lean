/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
import all Library.ThirdParty.TauCeti.Topology.WedgeSum
public import ShortFan.Definitions
public import ShortFan.TheoremC
public import Library.Base016.CpfApi
public import ClusterFan.MainTheorems.SignLaw
public import ClusterFan.MainTheorems.DoubledFan

@[expose] public section

/-!
# From the statements of the library to the statements of `Challenge.lean`

=== HAND PROOF
A representation `ρ` with `s_i v = v - 2 (α_i, v) α_i` for all `i` is the geometric representation of the library, because the `s_i` generate `W` (`rep_unique`). After this
substitution most definitions of `ShortFan/Definitions.lean` are those of the library with other names, so they are equal by definition. The other ones need these steps.
(1) `pos_eq`: the position is the level-one case of the position of the library. (2) `CPF_eq`: the library writes the point of a vertex as `c_0 λ_b` in place of `λ_b`; the change of
`g` to `g c_0` permutes the faces. (3) `linked_iff`, `Fan_eq`: so the linked pairs and the fan are equal. (4) `wedgeHomeo`: the wedge of the library and the quotient `Wedge` are
homeomorphic, by the universal properties of the two quotients. (5) `S9Top.realHomeo`: the realization of the library is the set of the barycentric coordinates.

=== FIDELITY
No statement of the paper is here. The statements are in `Challenge.lean`, and `Solution.lean` has the same types.
-/

namespace ShortFan.Bridge

open F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## Wedges and realizations -/

section Top

/-- the wedge of the library is the quotient `Wedge` -/
theorem wh (n k : ℕ) : Nonempty (↥(TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin k) => n)) ≃ₜ DoubledFan.Wedge n k) := ⟨{
  toFun := TauCeti.WedgeSum.lift (x := fun i : ULift.{0} (Fin k) => TopCat.sphereBasepoint.{0} n)
    (fun i => ⟨fun y => Quot.mk _ (Sum.inr (i.down, y.down)), continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_uliftDown))⟩)
    (Quot.mk _ (Sum.inl ())) (fun i => (Quot.sound ⟨rfl, i.down, _, rfl, rfl⟩).symm)
  invFun := Quot.lift (Sum.elim (fun _ => TauCeti.WedgeSum.base fun i : ULift.{0} (Fin k) => TopCat.sphereBasepoint.{0} n)
      fun p => TauCeti.WedgeSum.incl (fun i : ULift.{0} (Fin k) => TopCat.sphereBasepoint.{0} n) ⟨p.1⟩ (ULift.up p.2)) (by
    rintro a b ⟨rfl, i, x, hx, rfl⟩
    have : (ULift.up x : TopCat.sphere.{0} n) = TopCat.sphereBasepoint.{0} n := congrArg ULift.up (Subtype.ext hx)
    exact (TauCeti.WedgeSum.incl_apply_self _).symm.trans
      (congrArg (TauCeti.WedgeSum.incl (fun i : ULift.{0} (Fin k) => TopCat.sphereBasepoint.{0} n) (ULift.up i)) this.symm))
  left_inv w := by
    induction w using TauCeti.WedgeSum.ind with
    | base => simp only [TauCeti.WedgeSum.lift_base]; rfl
    | incl i y => simp only [TauCeti.WedgeSum.lift_incl]; rfl
  right_inv w := by
    induction w using Quot.ind with
    | _ a => rcases a with ⟨⟩ | ⟨i, y⟩
             · exact TauCeti.WedgeSum.lift_base _ _ _
             · exact TauCeti.WedgeSum.lift_incl _ _ _ _ _
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := by
    refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_const, ?_⟩)
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (ContinuousMap.continuous (TauCeti.WedgeSum.incl (fun i : ULift.{0} (Fin k) => TopCat.sphereBasepoint.{0} n) (ULift.up i))).comp continuous_uliftUp }⟩

theorem wedgeHomeo {d : ℤ} (hd : ¬ d < 0) (k : ℕ) : Nonempty (P7C55S.SphereWedge d k ≃ₜ DoubledFan.Wedge d.toNat k) := by
  obtain ⟨e⟩ := wh d.toNat k
  exact ⟨(TopCat.homeoOfIso (CategoryTheory.eqToIso (if_neg hd : P7C55S.sphereWedgeTop d k = _))).trans e⟩

theorem link_complex {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : F1.IsComplex K) {s : Finset V} (hs : s ∈ K) : F1.IsComplex (F1.link K s) := by
  refine ⟨Finset.mem_filter.2 ⟨hK.1, Finset.disjoint_empty_left s, by rwa [Finset.empty_union]⟩, fun t ht u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
  exact Finset.mem_filter.2 ⟨hK.2 t h1 u hu, Finset.disjoint_of_subset_left hu h2, hK.2 _ h3 _ (Finset.union_subset_union hu (Finset.Subset.refl s))⟩

theorem isWedge_of {V : Type} [LinearOrder V] {L : Finset (Finset V)} (hL : F1.IsComplex L) {k : ℕ} {d : ℤ}
    (e : ContinuousMap.HomotopyEquiv (P7C55S.Realization L) (P7C55S.SphereWedge d k)) : DoubledFan.IsWedge ↥(DoubledFan.Realization L) d := by
  have r : P7C55S.Realization L ≃ₜ ↥(DoubledFan.Realization L) := S9Top.realHomeo hL
  unfold DoubledFan.IsWedge
  split_ifs with hd
  · refine ⟨fun x => ?_⟩
    have y : ↥(P7C55S.sphereWedgeTop d k) := e.toFun (r.symm x)
    have h : P7C55S.sphereWedgeTop d k = TopCat.of Empty := if_pos hd
    rw [h] at y
    exact Empty.elim y
  · obtain ⟨u⟩ := wedgeHomeo hd k
    exact ⟨k, ⟨(r.symm.toHomotopyEquiv.trans e).trans u.toHomotopyEquiv⟩⟩

theorem isGood_of {V : Type} [LinearOrder V] {K : Finset (Finset V)} (h : ClusterFan.Challenge.IsGood K) : DoubledFan.IsGood K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun s hs => ?_⟩
  obtain ⟨k, ⟨e⟩⟩ := h4 s hs
  exact isWedge_of (link_complex h3.1 hs) e

end Top

/-! ## The action, the complex and the fan -/

section
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem rep_simple (i : B) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v
    = v - (2 * DoubledFan.form M (DoubledFan.simpleRoot i) v) • DoubledFan.simpleRoot i := by
  have h : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) = F16.CoxeterMatrix.geometricReflection M i :=
    cs.lift_apply_simple (F16.CoxeterMatrix.isLiftable_geometricReflection M) i
  rw [h]; rfl

theorem rep_unique {ρ : Representation ℝ W (B →₀ ℝ)} (h : DoubledFan.IsAction cs ρ) : ρ = F16.CoxeterSystem.geometricRepresentation cs :=
  cs.ext_simple fun i => LinearMap.ext fun v => (h i v).trans (rep_simple cs i v).symm

variable {cs} (χ : Bicolouring cs) [Fintype B]

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem alt_eq {G : Type*} [Monoid G] (k : ℕ) : ∀ x y : G, DoubledFan.alt x y k = F16.altProd x y k := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro x y; exact congrArg (x * ·) (ih y x)

theorem pos_eq (b : B →₀ ℝ) : DoubledFan.pos σ χ b = P1OF.pos χ 1 (b, 1) := by
  unfold DoubledFan.pos P1OF.pos P1OF.sliceOf P1OF.InSlice
  simp only [alt_eq, one_mul, Nat.sub_self, zero_mul, add_zero]
  rfl

theorem time_eq : DoubledFan.time σ χ = ClusterFan.Challenge.time χ := by
  funext b m
  unfold DoubledFan.time ClusterFan.Challenge.time
  rw [pos_eq]; rfl

theorem isGE_eq [DecidableEq B] [Finite W] : DoubledFan.IsGE σ χ = ClusterFan.Challenge.IsGE χ := by
  funext a b G E
  unfold DoubledFan.IsGE ClusterFan.Challenge.IsGE
  rw [time_eq]; rfl

theorem ray_eq [Finite W] : DoubledFan.ray σ χ = ClusterFan.Challenge.rho cs χ := by
  funext ν v
  unfold DoubledFan.ray ClusterFan.Challenge.rho
  rw [pos_eq]; rfl

theorem linked_iff [Finite W] (v v' : CPFVtx B) : DoubledFan.Linked σ χ v v' ↔ ClusterFan.Challenge.Linked cs χ v v' := by
  unfold DoubledFan.Linked ClusterFan.Challenge.Linked
  rw [time_eq]; rfl

variable [DecidableEq B] [Finite W] (hM : F16.IsIrreducible M)
include hM

theorem CPF_eq : DoubledFan.CPF σ χ = F16.cpf cs χ := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have key : ∀ f ∈ F16.gammaC χ, ∀ g : W, ∀ b ∈ f, (⟨b, σ g (DoubledFan.lam χ b)⟩ : CPFVtx B) = ⟨b, σ (g * χ.prod false) (F16.xv χ b)⟩ := by
    intro f hf g b hb
    have ha : b ∈ F16.aPos cs := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1 hb
    have h1 : DoubledFan.lam χ b = σ (χ.prod false) (F16.xv χ b) := ClusterFan.MainTheorems.lam_xv cs χ hM ha
    rw [h1, map_mul]; rfl
  ext s
  unfold DoubledFan.CPF F16.cpf
  constructor
  · intro h
    obtain ⟨⟨f, g⟩, hf, rfl⟩ := Finset.mem_image.1 h
    have hf' : f ∈ F16.gammaC χ := (Finset.mem_product.1 hf).1
    exact Finset.mem_image.2 ⟨(f, g * χ.prod false), Finset.mem_product.2 ⟨hf', Finset.mem_univ _⟩, Finset.image_congr fun b hb => (key f hf' g b hb).symm⟩
  · intro h
    obtain ⟨⟨f, g⟩, hf, rfl⟩ := Finset.mem_image.1 h
    have hf' : f ∈ F16.gammaC χ := (Finset.mem_product.1 hf).1
    refine Finset.mem_image.2 ⟨(f, g * χ.prod false), Finset.mem_product.2 ⟨hf', Finset.mem_univ _⟩, Finset.image_congr fun b hb => ?_⟩
    refine (key f hf' (g * χ.prod false) b hb).trans ?_
    rw [mul_assoc, ClusterFan.MainTheorems.cc cs χ false, mul_one]

theorem Fan_eq : DoubledFan.Fan σ χ = ClusterFan.Challenge.Fan cs χ := by
  unfold DoubledFan.Fan
  rw [CPF_eq χ hM, ray_eq]
  ext K
  constructor
  · rintro ⟨A, A', ⟨h1, h2, h3⟩, h4⟩
    exact ⟨A, A', ⟨h1, h2, fun v hv v' hv' => (linked_iff χ v v').1 (h3 v hv v' hv')⟩, h4⟩
  · rintro ⟨A, A', ⟨h1, h2, h3⟩, h4⟩
    exact ⟨A, A', ⟨h1, h2, fun v hv v' hv' => (linked_iff χ v v').2 (h3 v hv v' hv')⟩, h4⟩

end

end ShortFan.Bridge
