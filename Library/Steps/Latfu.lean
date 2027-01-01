/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base001.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LLLATL
open F1
open scoped BigOperators
universe u v
variable {V : Type u} {W : Type v} [LinearOrder V] [LinearOrder W]
variable {X : Finset (Finset V)}

structure SimplicialInvolution (X : Finset (Finset V)) where
  perm : Equiv.Perm V
  twice : Function.Involutive perm
  preserves : ∀ s ∈ X, s.map perm.toEmbedding ∈ X

variable (g : SimplicialInvolution X)

omit [LinearOrder V] in
theorem map_twice (s : Finset V) :
    (s.map g.perm.toEmbedding).map g.perm.toEmbedding = s := by
  have h : g.perm.toEmbedding.trans g.perm.toEmbedding = Function.Embedding.refl V :=
    DFunLike.ext _ _ (fun x => g.twice x)
  rw [Finset.map_map, h, Finset.map_refl]

def facePerm (i : ℤ) : Equiv.Perm (faces X i) :=
  let f (s : faces X i) : faces X i :=
    ⟨s.val.map g.perm.toEmbedding, by
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
      exact Finset.mem_filter.mpr ⟨g.preserves _ hs, by simpa using hc⟩⟩
  ⟨f, f, fun s => Subtype.ext (map_twice g s.val), fun s => Subtype.ext (map_twice g s.val)⟩

omit [LinearOrder V] in
theorem facePerm_twice (i : ℤ) (s : faces X i) :
    facePerm g i (facePerm g i s) = s := (facePerm g i).left_inv s

def inversionFactor (x y : V) : ℤ := if x < y ∧ g.perm y < g.perm x then -1 else 1

def orientation (s : Finset V) : ℤ := ∏ x ∈ s, ∏ y ∈ s, inversionFactor g x y

theorem orientation_map (s : Finset V) :
    orientation g (s.map g.perm.toEmbedding) = orientation g s := by
  unfold orientation
  simp only [Finset.prod_map, Equiv.coe_toEmbedding]
  rw [Finset.prod_comm]
  have h (x : V) : g.perm (g.perm x) = x := g.twice x
  simp only [inversionFactor, h, and_comm]

theorem orientation_sq (s : Finset V) :
    orientation g s * orientation g s = 1 := by
  unfold orientation
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro x _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro y _
  unfold inversionFactor
  split <;> decide

theorem pair_sign (x v : V) :
    inversionFactor g v x * inversionFactor g x v =
      (if x < v then (-1 : ℤ) else 1) * (if g.perm x < g.perm v then -1 else 1) := by
  rcases lt_trichotomy x v with h | rfl | h
  · have hn := (g.perm.injective.ne h.ne)
    rcases lt_or_gt_of_ne hn with k | k <;>
      simp [inversionFactor, h, h.asymm, k, k.asymm]
  · simp [inversionFactor]
  · have hn := (g.perm.injective.ne h.ne')
    rcases lt_or_gt_of_ne hn with k | k <;>
      simp [inversionFactor, h, h.asymm, k, k.asymm]

theorem sign_as_prod (s : Finset V) (v : V) :
    sign s v = ∏ x ∈ s, (if x < v then (-1 : ℤ) else 1) := by
  simp [sign, Finset.prod_ite]

theorem orientation_insert (s : Finset V) (v : V) (hv : v ∉ s) :
    orientation g (insert v s) = orientation g s * sign s v *
      sign (s.map g.perm.toEmbedding) (g.perm v) := by
  simp only [orientation, Finset.prod_insert hv, Finset.prod_mul_distrib,
    sign_as_prod, Finset.prod_map, Equiv.coe_toEmbedding]
  have hd : inversionFactor g v v = 1 := by simp [inversionFactor]
  have h := Finset.prod_congr (s₁ := s) (s₂ := s) rfl (fun x _ => pair_sign g x v)
  simp only [Finset.prod_mul_distrib] at h
  rw [hd, one_mul]
  linear_combination (∏ x ∈ s, ∏ y ∈ s, inversionFactor g x y) * h

theorem sign_erase (s : Finset V) (v : V) : sign (s.erase v) v = sign s v := by
  unfold sign
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩

theorem erase_orientation (s : Finset V) (v : V) (hv : v ∈ s) :
    sign s v * orientation g s =
      orientation g (s.erase v) * sign (s.map g.perm.toEmbedding) (g.perm v) := by
  have h := orientation_insert g (s.erase v) v (Finset.notMem_erase v s)
  rw [Finset.insert_erase hv, sign_erase, Finset.map_erase, Equiv.coe_toEmbedding, sign_erase] at h
  have hsq : sign s v * sign s v = 1 := by
    simp [sign, ← mul_pow]
  rw [h]
  linear_combination (orientation g (s.erase v) * sign (s.map g.perm.toEmbedding) (g.perm v)) * hsq

def chainAction (i : ℤ) : Chains X i →ₗ[ℤ] Chains X i where
  toFun c t := orientation g t.val * c (facePerm g i t)
  map_add' c b := by ext t; simp [mul_add]
  map_smul' r c := by ext t; simp [mul_left_comm]

theorem matrix_natural (m n : ℤ) (t : faces X n) (s : faces X m) :
    bdMatrix X m n t s * orientation g s.val =
      orientation g t.val * bdMatrix X m n (facePerm g n t) (facePerm g m s) := by
  change (_ * _) = _ * (∑ w ∈ s.val.map g.perm.toEmbedding,
    if (s.val.map g.perm.toEmbedding).erase w = t.val.map g.perm.toEmbedding then
      sign (s.val.map g.perm.toEmbedding) w else 0)
  simp only [bdMatrix, Finset.sum_map, ← Finset.map_erase, Finset.map_inj,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs with h
  · rw [← h]
    exact erase_orientation g _ _ hv
  · simp

theorem chainAction_boundary (m n : ℤ) (c : Chains X m) :
    bd X m n (chainAction g m c) = chainAction g n (bd X m n c) := by
  funext t
  change (∑ s, bdMatrix X m n t s * (orientation g s.val * c (facePerm g m s))) =
    orientation g t.val * (∑ s, bdMatrix X m n (facePerm g n t) s * c s)
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (facePerm g m)
  intro s
  rw [← mul_assoc, matrix_natural, mul_assoc]

theorem chainAction_twice (i : ℤ) (c : Chains X i) : chainAction g i (chainAction g i c) = c := by
  funext s
  change orientation g s.val * (orientation g (s.val.map _) * c (facePerm g i (facePerm g i s))) = c s
  rw [facePerm_twice, orientation_map, ← mul_assoc, orientation_sq, one_mul]

abbrev cycles (X : Finset (Finset V)) (i : ℤ) := LinearMap.ker (bd X i (i-1))

abbrev boundariesInCycles (X : Finset (Finset V)) (i : ℤ) :=
  (LinearMap.range (bd X (i+1) i)).comap (cycles X i).subtype

def cycleAction (i : ℤ) : cycles X i →ₗ[ℤ] cycles X i :=
  (chainAction g i).restrict (by
    intro c hc
    change bd X i (i-1) _ = 0
    rw [chainAction_boundary, show bd X i (i-1) c = 0 from hc, map_zero])

structure InvolutionModule (M : Type*) [AddCommGroup M] [Module ℤ M] where
  act : M →ₗ[ℤ] M
  twice : Function.Involutive act

def homologyAction (i : ℤ) : InvolutionModule (homology X i) where
  act := (boundariesInCycles X i).mapQ _ (cycleAction g i) (by
    intro z hz
    obtain ⟨w, hw⟩ := hz
    exact ⟨chainAction g (i+1) w, by
      change bd X (i+1) i _ = chainAction g i z.val
      rw [chainAction_boundary, hw]; rfl⟩)
  twice := by
    intro x
    obtain ⟨z, rfl⟩ := (boundariesInCycles X i).mkQ_surjective x
    apply congrArg (boundariesInCycles X i).mkQ
    exact Subtype.ext (chainAction_twice g i z.val)

abbrev FacePoset (K : Finset (Finset W)) := {s : Finset W // s ∈ K ∧ s.Nonempty}

abbrev StableFacePoset (g : SimplicialInvolution X) :=
  {s : Finset V // s ∈ X ∧ s.Nonempty ∧ s.map g.perm.toEmbedding = s}

def PresentsFixedComplex (g : SimplicialInvolution X) (K : Finset (Finset W)) : Prop :=
  IsComplex K ∧ Nonempty (FacePoset K ≃o StableFacePoset g)

def signedCopies (positive : Bool) (n : ℕ) : InvolutionModule (Fin n → ℤ) where
  act := if positive then LinearMap.id else -LinearMap.id
  twice := by cases positive <;> intro x <;> simp

def regularCopies (c : ℕ) : InvolutionModule ((Fin c → ℤ) × (Fin c → ℤ)) where
  act := (LinearEquiv.prodComm ℤ _ _).toLinearMap
  twice := fun _ => rfl

def productAction {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (a : InvolutionModule A) (b : InvolutionModule B) : InvolutionModule (A × B) where
  act := a.act.prodMap b.act
  twice := fun ⟨x,y⟩ => Prod.ext (a.twice x) (b.twice y)

def EquivariantlyIsomorphic {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (a : InvolutionModule A) (b : InvolutionModule B) : Prop :=
  ∃ e : A ≃ₗ[ℤ] B, ∀ x, e (a.act x) = b.act (e x)

def STMT_LATL : Prop :=
  ∀ {V : Type u} {W : Type v} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (g : SimplicialInvolution X) (K : Finset (Finset W))
    (m d : ℤ) (N : ℕ), IsComplex X → dim X = m → PresentsFixedComplex g K →
    -1 ≤ d → d ≤ m → (∀ i, i ≠ m → Subsingleton (homology X i)) →
    (∀ i, i ≠ d → Subsingleton (homology K i)) → Nonempty (homology K d ≃ₗ[ℤ] (Fin N → ℤ)) →
    EquivariantlyIsomorphic (homologyAction g m)
      (productAction (signedCopies (decide (Even (m-d))) N)
        (regularCopies ((Module.finrank ℤ (homology X m) - N) / 2)))

def INPUT_LATL_DR : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (t : InvolutionModule M), ∃ a b c : ℕ, EquivariantlyIsomorphic t
      (productAction (signedCopies true a) (productAction (signedCopies false b) (regularCopies c)))

end LLLATL

namespace LLLATLCheck
open F1 LLLATL

def twoVertices : Finset (Finset Bool) := {∅, {false}, {true}}

theorem twoVertices_isComplex : IsComplex twoVertices := by unfold IsComplex; decide

def swap : SimplicialInvolution twoVertices where
  perm := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  twice := Bool.not_not
  preserves := by decide

def identity : SimplicialInvolution twoVertices where
  perm := Equiv.refl _
  twice := fun _ => rfl
  preserves := by decide

private def leftVertex : faces twoVertices 0 := ⟨{false}, by decide⟩
private def rightVertex : faces twoVertices 0 := ⟨{true}, by decide⟩
private def emptyFace : faces twoVertices (-1) := ⟨∅, by decide⟩

private theorem zeroFaces : (Finset.univ : Finset (faces twoVertices 0)) =
    {leftVertex, rightVertex} := by decide

private theorem zeroFace_cases (t : faces twoVertices 0) : t = leftVertex ∨ t = rightVertex := by
  have h := Finset.mem_univ t
  simpa only [zeroFaces, Finset.mem_insert, Finset.mem_singleton] using h

private theorem augmentation (c : Chains twoVertices 0) :
    bd twoVertices 0 (-1) c emptyFace = c leftVertex + c rightVertex := by
  change (∑ s, bdMatrix twoVertices 0 (-1) emptyFace s * c s) = _
  have hl : bdMatrix twoVertices 0 (-1) emptyFace leftVertex = 1 := by decide
  have hr : bdMatrix twoVertices 0 (-1) emptyFace rightVertex = 1 := by decide
  have hne : leftVertex ≠ rightVertex := by decide
  rw [zeroFaces]
  simp [hne, hl, hr]

private theorem cycle_iff (c : Chains twoVertices 0) :
    c ∈ cycles twoVertices 0 ↔ c leftVertex + c rightVertex = 0 := by
  constructor
  · intro h
    rw [← augmentation]
    exact congrFun (show bd twoVertices 0 (-1) c = 0 from h) emptyFace
  · intro h
    change bd twoVertices 0 (-1) c = 0
    funext t
    have hall : ∀ x : faces twoVertices (-1), x = emptyFace := by decide
    rw [hall t, augmentation, h]
    rfl

private theorem boundaries_eq_bot : boundariesInCycles twoVertices 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨c, hc⟩ := hx
  have he : ∀ t : faces twoVertices (0+1), False := by decide
  have hz : c = 0 := funext fun t => (he t).elim
  rw [hz, map_zero] at hc
  exact Subtype.ext hc.symm

private def evaluateLeft : cycles twoVertices 0 →ₗ[ℤ] ℤ where
  toFun z := z.val leftVertex
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def twoVertexH0 : homology twoVertices 0 ≃ₗ[ℤ] ℤ :=
  ((boundariesInCycles twoVertices 0).quotEquivOfEqBot boundaries_eq_bot).trans <|
    LinearEquiv.ofBijective evaluateLeft (by
      constructor
      · intro a b hab
        change a.val leftVertex = b.val leftVertex at hab
        have ha := (cycle_iff _).mp a.property
        have hb := (cycle_iff _).mp b.property
        apply Subtype.ext
        funext t
        rcases zeroFace_cases t with rfl | rfl
        · exact hab
        · omega
      · intro k
        let c : Chains twoVertices 0 := fun t => if t = leftVertex then k else -k
        have hn : rightVertex ≠ leftVertex := by decide
        have hc : c ∈ cycles twoVertices 0 := (cycle_iff c).mpr (by simp [c, hn])
        exact ⟨⟨c, hc⟩, by change (if leftVertex = leftVertex then k else -k) = k; simp⟩)

private theorem action_on_class (g : SimplicialInvolution twoVertices) (z : cycles twoVertices 0) :
    twoVertexH0 ((homologyAction g 0).act ((boundariesInCycles twoVertices 0).mkQ z)) =
      orientation g leftVertex.val * z.val (facePerm g 0 leftVertex) := rfl

theorem swap_acts_by_negation : (homologyAction swap 0).act = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (boundariesInCycles twoVertices 0).mkQ_surjective x
  apply twoVertexH0.injective
  rw [action_on_class]
  have hs : orientation swap leftVertex.val = 1 := by decide
  have hv : facePerm swap 0 leftVertex = rightVertex := by decide
  rw [hs, one_mul, hv]
  change z.val rightVertex = twoVertexH0 (-((boundariesInCycles twoVertices 0).mkQ z))
  rw [map_neg]
  change z.val rightVertex = -z.val leftVertex
  have h := (cycle_iff _).mp z.property
  omega

theorem identity_acts_by_one : (homologyAction identity 0).act = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (boundariesInCycles twoVertices 0).mkQ_surjective x
  apply twoVertexH0.injective
  rw [action_on_class]
  have hs : orientation identity leftVertex.val = 1 := by decide
  have hv : facePerm identity 0 leftVertex = leftVertex := by decide
  rw [hs, one_mul, hv]
  rfl

theorem plant_swap_identity : ¬ (homologyAction swap 0).act = LinearMap.id := by
  rw [swap_acts_by_negation]
  intro h
  obtain ⟨x, hx⟩ := twoVertexH0.surjective 1
  have hneg : -x = x := DFunLike.congr_fun h x
  have : -(1 : ℤ) = 1 := by simpa only [map_neg, hx] using congrArg twoVertexH0 hneg
  omega

end LLLATLCheck

/-- the lattice sentence with NO input (DR proved). -/
def LULATFU.UNIT_LATFU : Prop := LLLATL.STMT_LATL.{0, 0}

namespace HXLATFUAux

namespace DR

open LLLATL

variable {M : Type} [AddCommGroup M]
variable {W : Type} [AddCommGroup W]

/-- Divide out the content of a vector. The ideal of values of the dual gives
both the common divisor of the coordinates and the Bézout functional. -/
theorem primitiveFactor [Module.Free ℤ M] [Module.Finite ℤ M] (d : M) (hd : d ≠ 0) :
    ∃ (m : ℤ) (z : M) (l : M →ₗ[ℤ] ℤ), m ≠ 0 ∧ d = m • z ∧ l z = 1 := by
  classical
  let e := (Module.finBasis ℤ M).equivFun
  let I : Ideal ℤ := LinearMap.range (LinearMap.applyₗ d : (M →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ)
  let m := Submodule.IsPrincipal.generator I
  obtain ⟨l, hl⟩ := Submodule.IsPrincipal.generator_mem I
  change l d = m at hl
  have hdiv (i : Fin (Module.finrank ℤ M)) : m ∣ e d i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      ⟨(LinearMap.proj i).comp e.toLinearMap, rfl⟩
  choose w hw using hdiv
  let z := e.symm w
  have hdz : d = m • z := by
    apply e.injective
    rw [map_smul, show e z = w from e.apply_symm_apply _]
    exact funext hw
  have hm : m ≠ 0 := fun h => hd (by simpa [h] using hdz)
  refine ⟨m, z, l, hm, hdz, ?_⟩
  rw [hdz, map_smul, smul_eq_mul] at hl
  exact mul_left_cancel₀ hm (hl.trans (mul_one m).symm)

/-- A coordinate on the image of the norm is a surjective invariant functional. -/
theorem normCoordinate [Module.Free ℤ M] [Module.Finite ℤ M] (t : InvolutionModule M) :
    (∀ x, t.act x = -x) ∨
    ∃ (f : M →ₗ[ℤ] ℤ) (u : M), (∀ x, f (t.act x) = f x) ∧ f u = 1 := by
  classical
  let N : M →ₗ[ℤ] M := LinearMap.id + t.act
  let B := Module.finBasis ℤ (LinearMap.range N)
  by_cases hi : Nonempty (Fin (Module.finrank ℤ (LinearMap.range N)))
  · obtain ⟨i⟩ := hi
    obtain ⟨u, hu⟩ := N.surjective_rangeRestrict (B i)
    refine Or.inr ⟨(B.coord i).comp N.rangeRestrict, u, ?_, ?_⟩
    · intro x
      apply congrArg (B.coord i)
      apply Subtype.ext
      change t.act x + t.act (t.act x) = x + t.act x
      rw [t.twice, add_comm]
    · change B.coord i (N.rangeRestrict u) = 1
      simp [hu, Module.Basis.coord_apply]
  · left
    intro x
    have hz := (B.forall_coord_eq_zero_iff (x := N.rangeRestrict x)).mp
      (fun i => (hi ⟨i⟩).elim)
    have h : x + t.act x = 0 := congrArg Subtype.val hz
    calc
      t.act x = (x + t.act x) - x := by abel
      _ = -x := by rw [h, zero_sub]

/-- A surjective invariant functional either splits equivariantly, or a
modified lift of 1 and its translate split off a regular representation. -/
theorem splitLift [Module.Free ℤ M] [Module.Finite ℤ M] (t : InvolutionModule M)
    (f : M →ₗ[ℤ] ℤ) (u : M) (hf : ∀ x, f (t.act x) = f x) (hu : f u = 1) :
    (∃ v, f v = 1 ∧ t.act v = v) ∨
    ∃ (q : M →ₗ[ℤ] ℤ) (v : M), q v = 1 ∧ q (t.act v) = 0 := by
  by_cases h : t.act u = u
  · exact Or.inl ⟨u, hu, h⟩
  obtain ⟨m, z, l, hm, hd, hl⟩ := primitiveFactor (t.act u - u) (sub_ne_zero.mpr h)
  have hz : t.act z = -z := by
    apply smul_right_injective M hm
    change m • (t.act z) = m • (-z)
    rw [← t.act.map_smul, smul_neg, ← hd, map_sub, t.twice]
    abel
  have hfz : f z = 0 := by
    have hh := congrArg f hd
    simp only [map_sub, hf, sub_self, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hm
  let k : ℤ := m / 2
  let v := u + k • z
  have hfv : f v = 1 := by simp [v, hfz, hu]
  have hdv : t.act v - v = (m - 2*k) • z := by
    calc
      t.act v - v = (t.act u - u) - (k • z + k • z) := by
        simp only [v, map_add, map_smul, hz, smul_neg]
        abel
      _ = (m - 2*k) • z := by rw [hd, sub_smul, two_mul, add_smul]
  by_cases he : m - 2*k = 0
  · exact Or.inl ⟨v, hfv, sub_eq_zero.mp (by simpa [he] using hdv)⟩
  · have ho : m - 2*k = 1 := by dsimp [k] at *; omega
    have hv : t.act v = z + v := sub_eq_iff_eq_add.mp (by simpa [ho] using hdv)
    let q := l - (l v) • f
    have hq : q v = 0 := by simp [q, hfv]
    have hqz : q z = 1 := by simp [q, hl, hfz]
    refine Or.inr ⟨q, t.act v, ?_, ?_⟩
    · rw [hv, map_add, hqz, hq, add_zero]
    · rw [t.twice, hq]

/-- Split an equivariant retraction using its section and its stable kernel. -/
theorem splitKernel (t : InvolutionModule M) (b : InvolutionModule W)
    (p : M →ₗ[ℤ] W) (s : W →ₗ[ℤ] M) (hs : ∀ y, p (s y) = y)
    (hp : ∀ x, p (t.act x) = b.act (p x)) (ht : ∀ y, t.act (s y) = s (b.act y)) :
    ∃ k : InvolutionModule (LinearMap.ker p),
      EquivariantlyIsomorphic t (productAction b k) := by
  let k : InvolutionModule (LinearMap.ker p) :=
    { act := t.act.restrict (p := LinearMap.ker p) (q := LinearMap.ker p) (by
        intro x hx
        change p (t.act x) = 0
        rw [hp, show p x = 0 from hx, map_zero])
      twice := fun x => Subtype.ext (t.twice x.val) }
  let e : (W × LinearMap.ker p) ≃ₗ[ℤ] M :=
    { toFun := fun y => s y.1 + y.2.val
      invFun := fun x => (p x, ⟨x - s (p x), by change p _ = 0; rw [map_sub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨y, z⟩
        have hz : p z.val = 0 := z.property
        apply Prod.ext
        · change p (s y + z.val) = y
          rw [map_add, hs, hz, add_zero]
        · apply Subtype.ext
          change s y + z.val - s (p (s y + z.val)) = z.val
          rw [map_add, hs, hz, add_zero]
          abel
      right_inv := by intro x; change s (p x) + (x - s (p x)) = x; abel
      map_add' := by
        intro x y
        change s (x.1 + y.1) + (x.2.val + y.2.val) = _
        rw [map_add]; abel
      map_smul' := by
        intro r x
        change s (r • x.1) + r • x.2.val = r • (s x.1 + x.2.val)
        rw [map_smul, smul_add] }
  refine ⟨k, e.symm, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  apply e.injective
  rw [e.apply_symm_apply]
  change t.act (s y.1 + y.2.val) = s (b.act y.1) + t.act y.2.val
  rw [map_add, ht]

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Model (a b c : ℕ) := Vec a × Vec b × Vec c × Vec c
abbrev modelAct (a b c : ℕ) : InvolutionModule (Model a b c) :=
  productAction (signedCopies true a) (productAction (signedCopies false b) (regularCopies c))
abbrev Classified (t : InvolutionModule M) : Prop :=
  ∃ a b c : ℕ, EquivariantlyIsomorphic t (modelAct a b c)

def trivialLine : InvolutionModule ℤ := ⟨LinearMap.id, fun _ => rfl⟩
def regularPlane : InvolutionModule (ℤ × ℤ) :=
  ⟨(LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap, fun _ => rfl⟩

theorem addLine (a b c : ℕ) : Classified (productAction trivialLine (modelAct a b c)) := by
  let h := Fin.consLinearEquiv ℤ (fun _ : Fin (a+1) => ℤ)
  let e : (ℤ × Model a b c) ≃ₗ[ℤ] Model (a+1) b c :=
    (LinearEquiv.prodAssoc ℤ _ _ _).symm.trans (h.prodCongr (LinearEquiv.refl ℤ _))
  exact ⟨a+1, b, c, e, fun _ => rfl⟩

theorem addPlane (a b c : ℕ) : Classified (productAction regularPlane (modelAct a b c)) := by
  let h := Fin.consLinearEquiv ℤ (fun _ : Fin (c+1) => ℤ)
  let shuffle : ((ℤ × ℤ) × Model a b c) ≃ₗ[ℤ]
      (Vec a × Vec b × (ℤ × Vec c) × (ℤ × Vec c)) :=
    { toFun := fun ⟨(p,q),x,y,z,w⟩ => (x,y,(p,z),(q,w))
      invFun := fun ⟨x,y,(p,z),(q,w)⟩ => ((p,q),x,y,z,w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : ((ℤ × ℤ) × Model a b c) ≃ₗ[ℤ] Model a b (c+1) :=
    shuffle.trans ((LinearEquiv.refl ℤ _).prodCongr
      ((LinearEquiv.refl ℤ _).prodCongr (h.prodCongr h)))
  exact ⟨a, b, c+1, e, fun _ => rfl⟩

theorem negativeModel [Module.Free ℤ M] [Module.Finite ℤ M] (t : InvolutionModule M)
    (h : ∀ x, t.act x = -x) : Classified t := by
  let d := Module.finrank ℤ M
  let e := (Module.finBasis ℤ M).equivFun
  let : Unique (Vec 0) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let : Unique (Vec 0 × Vec 0) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let j : M ≃ₗ[ℤ] Model 0 d 0 :=
    (e.trans LinearEquiv.prodUnique.symm).trans LinearEquiv.uniqueProd.symm
  refine ⟨0, d, 0, j, fun x => Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _))⟩
  change e (t.act x) = -(e x)
  rw [h, map_neg]

/-- Put the classified kernel beside the split summand. -/
theorem classifySplit [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ W] [Module.Finite ℤ W]
    (t : InvolutionModule M) (b : InvolutionModule W)
    (p : M →ₗ[ℤ] W) (s : W →ₗ[ℤ] M) (hs : ∀ y, p (s y) = y)
    (hp : ∀ x, p (t.act x) = b.act (p x)) (ht : ∀ y, t.act (s y) = s (b.act y))
    (hpos : 0 < Module.finrank ℤ W)
    (grow : ∀ i j k, Classified (productAction b (modelAct i j k)))
    (ih : Module.finrank ℤ (LinearMap.ker p) < Module.finrank ℤ M →
      ∀ k : InvolutionModule (LinearMap.ker p), Classified k) : Classified t := by
  obtain ⟨k, e, he⟩ := splitKernel t b p s hs hp ht
  have hr := e.finrank_eq
  rw [Module.finrank_prod] at hr
  obtain ⟨i,j,c,d,hd⟩ := ih (by omega) k
  obtain ⟨a',b',c',l,hl⟩ := grow i j c
  let D := (LinearEquiv.refl ℤ W).prodCongr d
  refine ⟨a', b', c', (e.trans D).trans l, ?_⟩
  intro x
  change l (D (e (t.act x))) = (modelAct a' b' c').act (l (D (e x)))
  rw [he, ← hl (D (e x))]
  apply congrArg l
  exact Prod.ext rfl (hd (e x).2)

theorem classifyRank (n : ℕ) : ∀ (A : Type) [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A], Module.finrank ℤ A = n →
    ∀ t : InvolutionModule A, Classified t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ _ hn t
    rcases normCoordinate t with hneg | ⟨f, u, hf, hu⟩
    · exact negativeModel t hneg
    rcases splitLift t f u hf hu with ⟨v, hv, htv⟩ | ⟨q, v, hv, htv⟩
    · let s := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v
      refine classifySplit t trivialLine f s ?_ hf ?_ (by simp) addLine ?_
      · intro y
        change f (y • v) = y
        simp [hv]
      · intro y
        change t.act (y • v) = y • v
        rw [map_smul, htv]
      · intro h k
        exact ih _ (h.trans_eq hn) _ rfl k
    · let p : A →ₗ[ℤ] (ℤ × ℤ) := q.prod (q.comp t.act)
      let s : (ℤ × ℤ) →ₗ[ℤ] A :=
        (LinearMap.fst ℤ ℤ ℤ).smulRight v + (LinearMap.snd ℤ ℤ ℤ).smulRight (t.act v)
      have hs : ∀ y, p (s y) = y := by
        rintro ⟨i,j⟩
        apply Prod.ext
        · change q (i • v + j • t.act v) = i
          simp [hv, htv]
        · change q (t.act (i • v + j • t.act v)) = j
          simp [hv, htv, t.twice v]
      have hp (x) : p (t.act x) = regularPlane.act (p x) :=
        Prod.ext rfl (congrArg q (t.twice x))
      have ht (y) : t.act (s y) = s (regularPlane.act y) := by
        change t.act (y.1 • v + y.2 • t.act v) = y.2 • v + y.1 • t.act v
        rw [map_add, map_smul, map_smul, t.twice, add_comm]
      apply classifySplit t regularPlane p s hs hp ht (by simp) addPlane
      intro h k
      exact ih _ (h.trans_eq hn) _ rfl k

end DR

theorem integralInvolutionClassification : LLLATL.INPUT_LATL_DR.{0} := by
  intro M group modM
  have hm : modM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst modM
  intro _ _ t
  exact DR.classifyRank _ M rfl t

namespace Lattice

open F1 LLLATL

theorem top_boundaries_eq_bot {V : Type*} [LinearOrder V] (X : Finset (Finset V))
    {m : ℤ} (hm : dim X = m) : boundariesInCycles X m = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨w, hw⟩ := hz
  have hempty (s : faces X (m + 1)) : False := by
    obtain ⟨hs, hcard⟩ := Finset.mem_filter.mp s.property
    have hle := Finset.le_sup (f := Finset.card) hs
    change ((X.sup Finset.card : ℕ) : ℤ) - 1 = m at hm
    omega
  have hw0 : w = 0 := funext fun s => (hempty s).elim
  rw [hw0, map_zero] at hw
  exact Subtype.ext hw.symm

abbrev normalAction (a b c : ℕ) :=
  productAction (signedCopies true a) (productAction (signedCopies false b) (regularCopies c))

theorem dr_top (dr : INPUT_LATL_DR.{0}) {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (g : SimplicialInvolution X) {m : ℤ} (hm : dim X = m) :
    ∃ a b c, EquivariantlyIsomorphic (homologyAction g m) (normalAction a b c) := by
  classical
  let e := (boundariesInCycles X m).quotEquivOfEqBot (top_boundaries_eq_bot X hm)
  let : Module.Free ℤ (homology X m) := Module.Free.of_equiv e.symm
  exact dr _ _

theorem normal_rank {M : Type*} [AddCommGroup M] [Module ℤ M] (t : InvolutionModule M)
    {a b c : ℕ} (h : EquivariantlyIsomorphic t (normalAction a b c)) :
    Module.finrank ℤ M = a + b + 2*c := by
  obtain ⟨e, _⟩ := h
  rw [e.finrank_eq]
  simp [Module.finrank_prod]
  omega

/-- Representatives and the norm relation for the two Tate groups of an involution. -/
def TateRep {M : Type*} [AddCommGroup M] [Module ℤ M] (t : InvolutionModule M) (p : Bool) :=
  {x : M // t.act x = if p then x else -x}

def TateRel {M : Type*} [AddCommGroup M] [Module ℤ M] (t : InvolutionModule M) (p : Bool)
    (u v : TateRep t p) : Prop :=
  ∃ w : M, u.val = v.val + (if p then w + t.act w else w - t.act w)

abbrev Tate {M : Type*} [AddCommGroup M] [Module ℤ M] (t : InvolutionModule M) (p : Bool) :=
  Quot (TateRel t p)

private def tateMap {M L : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup L] [Module ℤ L]
    {t : InvolutionModule M} {s : InvolutionModule L} (e : M →ₗ[ℤ] L)
    (he : ∀ x, e (t.act x) = s.act (e x)) (p : Bool) : Tate t p → Tate s p :=
  let f (u : TateRep t p) : TateRep s p := ⟨e u.val, by
    rw [← he, u.property]
    cases p <;> simp⟩
  Quot.map f (by
    intro u v h
    obtain ⟨w, hw⟩ := h
    refine ⟨e w, ?_⟩
    change e u.val = e v.val + _
    rw [hw]
    cases p <;> simp [he])

theorem tate_congr {M L : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup L] [Module ℤ L]
    {t : InvolutionModule M} {s : InvolutionModule L} (h : EquivariantlyIsomorphic t s)
    (p : Bool) : Nonempty (Tate t p ≃ Tate s p) := by
  obtain ⟨e, he⟩ := h
  have hi (y : L) : e.symm (s.act y) = t.act (e.symm y) := by
    apply e.injective
    simp [he]
  refine ⟨⟨tateMap e.toLinearMap he p, tateMap e.symm.toLinearMap hi p, ?_, ?_⟩⟩
  · intro z
    induction z using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (Subtype.ext (e.symm_apply_apply u.val))
  · intro z
    induction z using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (Subtype.ext (e.apply_symm_apply u.val))

private def residue (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

private theorem residue_double (x y : ℤ) : residue (x + (y+y)) = residue x := by
  apply Fin.ext
  change ((x + (y+y)) % 2).toNat = (x % 2).toNat
  omega

private theorem residue_lift (r : Fin 2) : residue (r.val : ℤ) = r := by
  apply Fin.ext
  change ((r.val : ℤ) % 2).toNat = r.val
  omega

private theorem residue_split (x : ℤ) : x = (residue x).val + (x/2 + x/2) := by
  change x = ((x % 2).toNat : ℤ) + (x/2 + x/2)
  omega

private abbrev Blocks (a b c : ℕ) :=
  (Fin a → ℤ) × (Fin b → ℤ) × (Fin c → ℤ) × (Fin c → ℤ)

private def positiveRep (a b c : ℕ) (f : Fin a → Fin 2) :
    TateRep (normalAction a b c) true :=
  ⟨(fun i => (f i).val, 0, 0, 0), by
    change ((fun i => ((f i).val : ℤ)), -(0 : Fin b → ℤ), (0 : Fin c → ℤ), (0 : Fin c → ℤ)) =
      ((fun i => ((f i).val : ℤ)), 0, 0, 0)
    simp⟩

private def negativeRep (a b c : ℕ) (f : Fin b → Fin 2) :
    TateRep (normalAction a b c) false :=
  ⟨(0, fun i => (f i).val, 0, 0), by
    let y : Fin b → ℤ := fun i => (f i).val
    change ((0 : Fin a → ℤ), -y, (0 : Fin c → ℤ), (0 : Fin c → ℤ)) =
      (-0, -y, -0, -0)
    simp⟩

def tateNormalEven (a b c : ℕ) : Tate (normalAction a b c) true ≃ (Fin a → Fin 2) where
  toFun := Quot.lift (fun u i => residue (u.val.1 i)) (by
    intro u v ⟨w, hw⟩
    funext i
    have hi := congrArg (fun k : Blocks a b c => k.1 i) hw
    change u.val.1 i = v.val.1 i + (w.1 i + w.1 i) at hi
    rw [hi, residue_double])
  invFun f := Quot.mk _ (positiveRep a b c f)
  right_inv f := funext fun i => residue_lift (f i)
  left_inv q := by
    induction q using Quot.ind with
    | _ u =>
      obtain ⟨⟨x,y,z,w⟩, h⟩ := u
      change (x,-y,w,z) = (x,y,z,w) at h
      have hy : y = 0 := by
        funext i
        have hi := congrArg (fun k : Blocks a b c => k.2.1 i) h
        change -(y i) = y i at hi
        change y i = 0
        omega
      have hw : w = z := congrArg (fun k : Blocks a b c => k.2.2.1) h
      subst y
      subst w
      symm
      apply Quot.sound
      refine ⟨(fun i => x i / 2, 0, z, 0), ?_⟩
      refine Prod.ext (funext fun i => residue_split (x i)) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change 0 = 0 + ((0 : Fin b → ℤ) + -0)
        simp
      · change z = 0 + (z + 0)
        simp
      · change z = 0 + (0 + z)
        simp

def tateNormalOdd (a b c : ℕ) : Tate (normalAction a b c) false ≃ (Fin b → Fin 2) where
  toFun := Quot.lift (fun u i => residue (u.val.2.1 i)) (by
    intro u v ⟨w, hw⟩
    funext i
    have hi := congrArg (fun k : Blocks a b c => k.2.1 i) hw
    change u.val.2.1 i = v.val.2.1 i + (w.2.1 i - -(w.2.1 i)) at hi
    rw [sub_neg_eq_add] at hi
    rw [hi, residue_double])
  invFun f := Quot.mk _ (negativeRep a b c f)
  right_inv f := funext fun i => residue_lift (f i)
  left_inv q := by
    induction q using Quot.ind with
    | _ u =>
      obtain ⟨⟨x,y,z,w⟩, h⟩ := u
      change (x,-y,w,z) = (-x,-y,-z,-w) at h
      have hx : x = 0 := by
        funext i
        have hi := congrArg (fun k : Blocks a b c => k.1 i) h
        change x i = -(x i) at hi
        change x i = 0
        omega
      have hw : w = -z := congrArg (fun k : Blocks a b c => k.2.2.1) h
      subst x
      subst w
      symm
      apply Quot.sound
      refine ⟨(0, fun i => y i / 2, z, 0), ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · change 0 = 0 + ((0 : Fin a → ℤ) - 0)
        simp
      · funext i
        change y i = (residue (y i)).val + (y i / 2 - -(y i / 2))
        rw [sub_neg_eq_add]
        exact residue_split _
      · change z = 0 + (z - 0)
        simp
      · change -z = 0 + (0 - z)
        simp

theorem normal_multiplicities {M : Type*} [AddCommGroup M] [Module ℤ M]
    {t : InvolutionModule M} {a b c : ℕ} (h : EquivariantlyIsomorphic t (normalAction a b c)) :
    Nat.card (Tate t true) = 2^a ∧ Nat.card (Tate t false) = 2^b := by
  constructor
  · obtain ⟨e⟩ := tate_congr h true
    simpa only [Nat.card_fun, Nat.card_fin] using
      Nat.card_congr (e.trans (tateNormalEven a b c))
  · obtain ⟨e⟩ := tate_congr h false
    simpa only [Nat.card_fun, Nat.card_fin] using
      Nat.card_congr (e.trans (tateNormalOdd a b c))

theorem decompose_of_tate {M : Type*} [AddCommGroup M] [Module ℤ M]
    {t : InvolutionModule M} {a b c N : ℕ} {s : Bool}
    (h : EquivariantlyIsomorphic t (normalAction a b c))
    (ht : ∀ p, Nat.card (Tate t p) = 2 ^ (if p = s then N else 0)) :
    EquivariantlyIsomorphic t
      (productAction (signedCopies s N) (regularCopies ((Module.finrank ℤ M - N) / 2))) := by
  obtain ⟨ha, hb⟩ := normal_multiplicities h
  have ha' := Nat.pow_right_injective (a := 2) (by decide) (ha.symm.trans (ht true))
  have hb' := Nat.pow_right_injective (a := 2) (by decide) (hb.symm.trans (ht false))
  have hr := normal_rank t h
  obtain ⟨e, he⟩ := h
  cases s with
  | false =>
    simp only [Bool.true_eq_false, ↓reduceIte] at ha' hb'
    subst a
    subst b
    have hc : (Module.finrank ℤ M - N) / 2 = c := by omega
    rw [hc]
    refine ⟨e.trans LinearEquiv.uniqueProd, fun x => ?_⟩
    change (e (t.act x)).2 = _
    rw [he]
    rfl
  | true =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ha' hb'
    subst a
    subst b
    have hc : (Module.finrank ℤ M - N) / 2 = c := by omega
    rw [hc]
    let drop := (LinearEquiv.refl ℤ (Fin N → ℤ)).prodCongr
      (LinearEquiv.uniqueProd (R := ℤ) (M₂ := Fin 0 → ℤ)
        (M := (Fin c → ℤ) × (Fin c → ℤ)))
    refine ⟨e.trans drop, fun x => ?_⟩
    change drop (e (t.act x)) = _
    rw [he]
    rfl

section DimensionShift

variable {A B C : Type*}
  [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C]

/-- The outgoing differential in each parity of the complete two-periodic resolution. -/
def tateD {M : Type*} [AddCommGroup M] [Module ℤ M] (t : InvolutionModule M) (p : Bool) :
    M →ₗ[ℤ] M :=
  if p then LinearMap.id - t.act else LinearMap.id + t.act

theorem tateD_tateD {t : InvolutionModule A} (p : Bool) (x : A) :
    tateD t (!p) (tateD t p x) = 0 := by
  have h := t.twice x
  cases p <;> simp [tateD, h]
  all_goals abel

private theorem tateD_eq_zero_iff {t : InvolutionModule A} (p : Bool) (x : A) :
    tateD t p x = 0 ↔ t.act x = if p then x else -x := by
  cases p with
  | false =>
    change x + t.act x = 0 ↔ t.act x = -x
    constructor
    · intro h
      calc t.act x = -(x) + (x + t.act x) := by abel
           _ = -x := by rw [h, add_zero]
    · intro h
      rw [h, add_neg_cancel]
  | true =>
    change x - t.act x = 0 ↔ t.act x = x
    exact sub_eq_zero.trans eq_comm

theorem tateD_natural {a : InvolutionModule A} {b : InvolutionModule B} (f : A →ₗ[ℤ] B)
    (hf : ∀ x, f (a.act x) = b.act (f x)) (p : Bool) (x : A) :
    f (tateD a p x) = tateD b p (f x) := by cases p <;> simp [tateD, hf]

private theorem rel_iff_diff {a : InvolutionModule A} {p : Bool} (x y : TateRep a p) :
    TateRel a p x y ↔ ∃ z, tateD a (!p) z = x.val - y.val := by
  cases p <;> simp only [TateRel, tateD, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply] <;>
    exact exists_congr fun z => by constructor <;> intro h <;> rw [h] <;> abel

private def tateSetoid (a : InvolutionModule A) (p : Bool) : Setoid (TateRep a p) where
  r := TateRel a p
  iseqv := {
    refl := fun x => (rel_iff_diff x x).mpr ⟨0, by simp⟩
    symm := fun {x y} h => by
      obtain ⟨z, hz⟩ := (rel_iff_diff x y).mp h
      exact (rel_iff_diff y x).mpr ⟨-z, by rw [map_neg, hz]; abel⟩
    trans := fun {x y w} h k => by
      obtain ⟨u, hu⟩ := (rel_iff_diff x y).mp h
      obtain ⟨v, hv⟩ := (rel_iff_diff y w).mp k
      exact (rel_iff_diff x w).mpr ⟨u+v, by rw [map_add, hu, hv]; abel⟩ }

private theorem tate_eq_iff {a : InvolutionModule A} {p : Bool} (x y : TateRep a p) :
    (Quot.mk _ x : Tate a p) = Quot.mk _ y ↔ TateRel a p x y :=
  ⟨fun h => Quotient.exact (s := tateSetoid a p) h, Quot.sound⟩

def TateAcyclic {M : Type*} [AddCommGroup M] [Module ℤ M] (t : InvolutionModule M) : Prop :=
  ∀ p x, tateD t p x = 0 → ∃ y, tateD t (!p) y = x

theorem regular_acyclic (c : ℕ) : TateAcyclic (regularCopies c) := by
  intro p ⟨x,y⟩ h
  have hy := congrArg Prod.snd h
  cases p
  · change y + x = 0 at hy
    refine ⟨(x,0), Prod.ext ?_ ?_⟩
    · change x - 0 = x
      simp
    · change 0 - x = y
      rw [zero_sub]
      exact (eq_neg_of_add_eq_zero_left hy).symm
  · change y - x = 0 at hy
    obtain rfl := sub_eq_zero.mp hy
    refine ⟨(y,0), Prod.ext ?_ ?_⟩
    · change y + 0 = y
      simp
    · change 0 + y = y
      simp

variable {a : InvolutionModule A} {b : InvolutionModule B} {c : InvolutionModule C}

/-- An equivariant short exact sequence of abelian groups with involution. -/
structure TateSES (a : InvolutionModule A) (b : InvolutionModule B) (c : InvolutionModule C) where
  incl : A →ₗ[ℤ] B
  proj : B →ₗ[ℤ] C
  incl_act : ∀ x, incl (a.act x) = b.act (incl x)
  proj_act : ∀ x, proj (b.act x) = c.act (proj x)
  injective : Function.Injective incl
  surjective : Function.Surjective proj
  exactAt : ∀ z, proj z = 0 ↔ ∃ v, incl v = z

private theorem TateSES.proj_incl (s : TateSES a b c) (v : A) : s.proj (s.incl v) = 0 :=
  (s.exactAt _).mpr ⟨v, rfl⟩

private def Corresponds (s : TateSES a b c) (p : Bool) (x : TateRep c p) (y : TateRep a (!p)) :=
  ∃ z, s.proj z = x.val ∧ tateD b p z = s.incl y.val

private theorem exists_connect (s : TateSES a b c) (p : Bool) (x : TateRep c p) :
    ∃ y, Corresponds s p x y := by
  obtain ⟨z, hz⟩ := s.surjective x.val
  obtain ⟨v, hv⟩ := (s.exactAt (tateD b p z)).mp (by
    rw [tateD_natural _ s.proj_act, hz]
    exact (tateD_eq_zero_iff _ _).mpr x.property)
  have hv0 : tateD a (!p) v = 0 := s.injective (by
    rw [tateD_natural _ s.incl_act, hv, tateD_tateD, map_zero])
  exact ⟨⟨v, (tateD_eq_zero_iff _ _).mp hv0⟩, z, hz, hv.symm⟩

private theorem exists_lift_connect (s : TateSES a b c) (hb : TateAcyclic b)
    (p : Bool) (y : TateRep a (!p)) : ∃ x, Corresponds s p x y := by
  have hy : tateD b (!p) (s.incl y.val) = 0 := by
    rw [← tateD_natural _ s.incl_act, (tateD_eq_zero_iff _ _).mpr y.property, map_zero]
  obtain ⟨z, hz⟩ := hb (!p) _ hy
  rw [Bool.not_not] at hz
  have hx : tateD c p (s.proj z) = 0 := by
    rw [← tateD_natural _ s.proj_act, hz, s.proj_incl]
  exact ⟨⟨_, (tateD_eq_zero_iff _ _).mp hx⟩, z, rfl, hz⟩

private theorem connect_rel_iff (s : TateSES a b c) (hb : TateAcyclic b) {p : Bool}
    {x x' : TateRep c p} {y y' : TateRep a (!p)}
    (h : Corresponds s p x y) (h' : Corresponds s p x' y') :
    TateRel c p x x' ↔ TateRel a (!p) y y' := by
  obtain ⟨z, hz, hzD⟩ := h
  obtain ⟨z', hz', hzD'⟩ := h'
  rw [rel_iff_diff, rel_iff_diff, Bool.not_not]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := s.surjective u
    obtain ⟨k, hk⟩ := (s.exactAt (z-z'-tateD b (!p) v)).mp (by
      rw [map_sub, map_sub, tateD_natural _ s.proj_act, hv, hu, hz, hz', sub_self])
    refine ⟨k, s.injective ?_⟩
    have hzero := tateD_tateD (t := b) (!p) v
    rw [Bool.not_not] at hzero
    rw [tateD_natural _ s.incl_act, hk, map_sub, map_sub, hzero, sub_zero, hzD, hzD', map_sub]
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hb p (z-z'-s.incl u) (by
      rw [map_sub, map_sub, ← tateD_natural _ s.incl_act, hu, map_sub, hzD, hzD', sub_self])
    exact ⟨s.proj v, by
      rw [← tateD_natural _ s.proj_act, hv, map_sub, map_sub, s.proj_incl, hz, hz', sub_zero]⟩

/-- The connecting isomorphism, in either parity, when the middle term is Tate-acyclic. -/
theorem tate_shift (s : TateSES a b c) (hb : TateAcyclic b) (p : Bool) :
    Nonempty (Tate c p ≃ Tate a (!p)) := by
  classical
  choose f hf using exists_connect s p
  let F : Tate c p → Tate a (!p) := Quot.map f (fun {x x'} h =>
    (connect_rel_iff s hb (hf x) (hf x')).mp h)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro q q'
    induction q using Quot.ind with
    | _ x =>
      induction q' using Quot.ind with
      | _ x' =>
        intro h
        exact Quot.sound ((connect_rel_iff s hb (hf x) (hf x')).mpr
          ((tate_eq_iff (f x) (f x')).mp h))
  · intro q
    induction q using Quot.ind with
    | _ y =>
      obtain ⟨x, hx⟩ := exists_lift_connect s hb p y
      exact ⟨Quot.mk _ x, Quot.sound ((connect_rel_iff s hb (hf x) hx).mp
        ((tateSetoid c p).refl x))⟩

/-- The other comparison needed at coincident top and fixed degrees. -/
theorem tate_inclusion (s : TateSES a b c) (hc : TateAcyclic c) (p : Bool) :
    Nonempty (Tate a p ≃ Tate b p) := by
  let f (x : TateRep a p) : TateRep b p := ⟨s.incl x.val, by
    apply (tateD_eq_zero_iff _ _).mp
    rw [← tateD_natural _ s.incl_act, (tateD_eq_zero_iff _ _).mpr x.property, map_zero]⟩
  refine ⟨Equiv.ofBijective (tateMap s.incl s.incl_act p) ⟨?_, ?_⟩⟩
  · intro q q'
    induction q using Quot.ind with
    | _ x =>
      induction q' using Quot.ind with
      | _ y =>
        intro h
        obtain ⟨z, hz⟩ := (rel_iff_diff _ _).mp ((tate_eq_iff (f x) (f y)).mp h)
        change tateD b (!p) z = s.incl x.val - s.incl y.val at hz
        have hpz : tateD c (!p) (s.proj z) = 0 := by
          rw [← tateD_natural _ s.proj_act, hz, map_sub, s.proj_incl, s.proj_incl, sub_self]
        obtain ⟨u, hu⟩ := hc (!p) _ hpz
        rw [Bool.not_not] at hu
        obtain ⟨v, hv⟩ := s.surjective u
        obtain ⟨w, hw⟩ := (s.exactAt (z-tateD b p v)).mp (by
          rw [map_sub, tateD_natural _ s.proj_act, hv, hu, sub_self])
        apply Quot.sound
        exact (rel_iff_diff x y).mpr ⟨w, s.injective (by
          rw [tateD_natural _ s.incl_act, hw, map_sub, tateD_tateD, sub_zero, hz, map_sub])⟩
  · intro q
    induction q using Quot.ind with
    | _ z =>
      have hz := (tateD_eq_zero_iff _ _).mpr z.property
      obtain ⟨u, hu⟩ := hc p (s.proj z.val) (by
        rw [← tateD_natural _ s.proj_act, hz, map_zero])
      obtain ⟨v, hv⟩ := s.surjective u
      obtain ⟨x, hx⟩ := (s.exactAt (z.val - tateD b (!p) v)).mp (by
        rw [map_sub, tateD_natural _ s.proj_act, hv, hu, sub_self])
      have hzero := tateD_tateD (t := b) (!p) v
      rw [Bool.not_not] at hzero
      have hcycle : tateD a p x = 0 := s.injective (by
        rw [tateD_natural _ s.incl_act, hx, map_sub, hz, hzero, sub_zero, map_zero])
      let y : TateRep a p := ⟨x, (tateD_eq_zero_iff _ _).mp hcycle⟩
      refine ⟨Quot.mk _ y, Eq.symm (Quot.sound ((rel_iff_diff z (f y)).mpr ⟨v, ?_⟩))⟩
      change tateD b (!p) v = z.val - s.incl x
      rw [hx]
      abel

end DimensionShift

section BoundedComplex

variable {A B C : Type*}
  [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C]
  {a : InvolutionModule A} {b : InvolutionModule B} {c : InvolutionModule C}

theorem tate_projection (s : TateSES a b c) (ha : TateAcyclic a) (p : Bool) :
    Nonempty (Tate b p ≃ Tate c p) := by
  let f (x : TateRep b p) : TateRep c p := ⟨s.proj x.val, by
    apply (tateD_eq_zero_iff _ _).mp
    rw [← tateD_natural _ s.proj_act, (tateD_eq_zero_iff _ _).mpr x.property, map_zero]⟩
  refine ⟨Equiv.ofBijective (tateMap s.proj s.proj_act p) ⟨?_, ?_⟩⟩
  · intro q q'
    induction q using Quot.ind with
    | _ x =>
      induction q' using Quot.ind with
      | _ y =>
        intro h
        obtain ⟨u, hu⟩ := (rel_iff_diff _ _).mp ((tate_eq_iff (f x) (f y)).mp h)
        change tateD c (!p) u = s.proj x.val - s.proj y.val at hu
        obtain ⟨v, hv⟩ := s.surjective u
        obtain ⟨w, hw⟩ := (s.exactAt (x.val-y.val-tateD b (!p) v)).mp (by
          rw [map_sub, map_sub, tateD_natural _ s.proj_act, hv, hu, sub_self])
        have hzero := tateD_tateD (t := b) (!p) v
        rw [Bool.not_not] at hzero
        have hcycle : tateD a p w = 0 := s.injective (by
          rw [tateD_natural _ s.incl_act, hw, map_sub, map_sub, hzero,
            (tateD_eq_zero_iff _ _).mpr x.property, (tateD_eq_zero_iff _ _).mpr y.property]
          simp)
        obtain ⟨k, hk⟩ := ha p w hcycle
        exact Quot.sound ((rel_iff_diff x y).mpr ⟨v + s.incl k, by
          rw [map_add, ← tateD_natural _ s.incl_act, hk, hw]; abel⟩)
  · intro q
    induction q using Quot.ind with
    | _ y =>
      obtain ⟨z, hz⟩ := s.surjective y.val
      obtain ⟨w, hw⟩ := (s.exactAt (tateD b p z)).mp (by
        rw [tateD_natural _ s.proj_act, hz, (tateD_eq_zero_iff _ _).mpr y.property])
      have hcycle : tateD a (!p) w = 0 := s.injective (by
        rw [tateD_natural _ s.incl_act, hw, tateD_tateD, map_zero])
      obtain ⟨k, hk⟩ := ha (!p) w hcycle
      rw [Bool.not_not] at hk
      have hx : tateD b p (z - s.incl k) = 0 := by
        rw [map_sub, ← tateD_natural _ s.incl_act, hk, hw, sub_self]
      let x : TateRep b p := ⟨_, (tateD_eq_zero_iff _ _).mp hx⟩
      refine ⟨Quot.mk _ x, congrArg (Quot.mk _) (a₁ := f x) (a₂ := y) (Subtype.ext ?_)⟩
      change s.proj (z - s.incl k) = y.val
      rw [map_sub, s.proj_incl, sub_zero, hz]

theorem tate_acyclic_iff_card {t : InvolutionModule A} :
    TateAcyclic t ↔ ∀ p, Nat.card (Tate t p) = 1 := by
  let zeroRep (p : Bool) : TateRep t p :=
    ⟨0, (tateD_eq_zero_iff _ _).mp (map_zero _)⟩
  constructor
  · intro h p
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨Quot.mk _ (zeroRep p)⟩⟩
    intro q q'
    induction q using Quot.ind with
    | _ x =>
      induction q' using Quot.ind with
      | _ y =>
        apply Quot.sound
        exact (rel_iff_diff x y).mpr (h p _ (by
          rw [map_sub, (tateD_eq_zero_iff _ _).mpr x.property,
            (tateD_eq_zero_iff _ _).mpr y.property, sub_self]))
  · intro h p x hx
    let r : TateRep t p := ⟨x, (tateD_eq_zero_iff _ _).mp hx⟩
    have hs := (Nat.card_eq_one_iff_unique.mp (h p)).1
    have hr := (tate_eq_iff r (zeroRep p)).mp (hs.elim _ _)
    simpa only [r, zeroRep, sub_zero] using (rel_iff_diff r (zeroRep p)).mp hr

/-- The two canonical short exact sequences in each degree of a chain complex.
`image i` is the image of the outgoing differential in degree `i`.
The augmentation degree can be placed at index zero. -/
structure TateChainData where
  term : ℕ → ModuleCat ℤ
  cycle : ℕ → ModuleCat ℤ
  image : ℕ → ModuleCat ℤ
  hom : ℕ → ModuleCat ℤ
  termAct : ∀ i, InvolutionModule (term i)
  cycleAct : ∀ i, InvolutionModule (cycle i)
  imageAct : ∀ i, InvolutionModule (image i)
  homAct : ∀ i, InvolutionModule (hom i)
  chainSES : ∀ i, TateSES (cycleAct i) (termAct i) (imageAct i)
  homSES : ∀ i, TateSES (imageAct (i+1)) (cycleAct i) (homAct i)

namespace TateChainData

variable (Q : TateChainData) (ht : ∀ i, TateAcyclic (Q.termAct i))
include ht

private theorem cycle_card (i : ℕ) (p : Bool) :
    Nat.card (Tate (Q.cycleAct i) p) = Nat.card (Tate (Q.imageAct i) (!p)) := by
  obtain ⟨e⟩ := tate_shift (Q.chainSES i) (ht i) (!p)
  simpa only [Bool.not_not] using (Nat.card_congr e).symm

private theorem image_step {i : ℕ} (hh : TateAcyclic (Q.homAct i)) (p : Bool) :
    Nat.card (Tate (Q.imageAct (i+1)) p) = Nat.card (Tate (Q.imageAct i) (!p)) := by
  obtain ⟨e⟩ := tate_inclusion (Q.homSES i) hh p
  exact (Nat.card_congr e).trans (Q.cycle_card ht i p)

private theorem cycle_before (h₀ : TateAcyclic (Q.imageAct 0)) (e : ℕ)
    (hh : ∀ j < e, TateAcyclic (Q.homAct j)) : TateAcyclic (Q.cycleAct e) := by
  have hi : ∀ k ≤ e, TateAcyclic (Q.imageAct k) := by
    intro k
    induction k with
    | zero => exact fun _ => h₀
    | succ k ih =>
      intro hk
      exact tate_acyclic_iff_card.mpr fun p =>
        (Q.image_step ht (hh k (by omega)) p).trans
          (tate_acyclic_iff_card.mp (ih (by omega)) (!p))
  exact tate_acyclic_iff_card.mpr fun p =>
    (Q.cycle_card ht e p).trans (tate_acyclic_iff_card.mp (hi e le_rfl) (!p))

theorem one_degree (h₀ : TateAcyclic (Q.imageAct 0)) (m : ℕ)
    (hh : ∀ j < m, TateAcyclic (Q.homAct j)) (hm : TateAcyclic (Q.imageAct (m+1))) :
    TateAcyclic (Q.homAct m) := by
  apply tate_acyclic_iff_card.mpr
  intro p
  obtain ⟨e⟩ := tate_projection (Q.homSES m) hm p
  exact (Nat.card_congr e).symm.trans (tate_acyclic_iff_card.mp (Q.cycle_before ht h₀ m hh) p)

private def flipBy : ℕ → Bool → Bool
  | 0, p => p
  | n+1, p => flipBy n (!p)

omit ht in
private theorem flipBy_parity (n : ℕ) (p : Bool) : flipBy n p = if Even n then p else !p := by
  induction n generalizing p with
  | zero => simp [flipBy]
  | succ n ih => rw [flipBy, ih]; simp [Nat.even_add_one]; split <;> simp_all

theorem two_degrees (h₀ : TateAcyclic (Q.imageAct 0)) (e n : ℕ)
    (hlo : ∀ j < e, TateAcyclic (Q.homAct j))
    (hgap : ∀ j, e < j → j < e+1+n → TateAcyclic (Q.homAct j))
    (htop : TateAcyclic (Q.imageAct (e+1+n+1))) (p : Bool) :
    Nat.card (Tate (Q.homAct (e+1+n)) p) =
      Nat.card (Tate (Q.homAct e) (if Even n then p else !p)) := by
  have hc := Q.cycle_before ht h₀ e hlo
  have base (q : Bool) : Nat.card (Tate (Q.imageAct (e+1)) q) =
      Nat.card (Tate (Q.homAct e) (!q)) := by
    obtain ⟨f⟩ := tate_shift (Q.homSES e) hc (!q)
    simpa only [Bool.not_not] using (Nat.card_congr f).symm
  have mid (k : ℕ) (hk : k ≤ n) (q : Bool) :
      Nat.card (Tate (Q.imageAct (e+1+k)) (!q)) =
        Nat.card (Tate (Q.homAct e) (flipBy k q)) := by
    induction k generalizing q with
    | zero => simpa [flipBy] using base (!q)
    | succ k ih =>
      exact (Q.image_step ht (hgap (e+1+k) (by omega) (by omega)) (!q)).trans
        (ih (by omega) (!q))
  obtain ⟨f⟩ := tate_projection (Q.homSES (e+1+n)) htop p
  rw [← flipBy_parity]
  exact (Nat.card_congr f).symm.trans ((Q.cycle_card ht _ p).trans (mid n le_rfl p))

end TateChainData

attribute [local instance high] Submodule.module Submodule.Quotient.module

private def restrictAction {t : InvolutionModule A} (S : Submodule ℤ A)
    (hS : ∀ x ∈ S, t.act x ∈ S) : InvolutionModule S where
  act := t.act.restrict hS
  twice x := Subtype.ext (t.twice x.val)

private def quotientAction {t : InvolutionModule A} (S : Submodule ℤ A)
    (hS : ∀ x ∈ S, t.act x ∈ S) : InvolutionModule (A ⧸ S) where
  act := S.mapQ S t.act (fun {x} hx => hS x hx)
  twice x := by
    obtain ⟨v, rfl⟩ := S.mkQ_surjective x
    exact congrArg S.mkQ (t.twice v)

/-- The natural-number indexing leaves room at index zero for the target of the
augmentation. Homology at index `i` of the associated data uses group `i+1`. -/
structure InvolutiveChains where
  group : ℕ → ModuleCat ℤ
  act : ∀ i, InvolutionModule (group i)
  d : ∀ i, group (i+1) →ₗ[ℤ] group i
  d_squared : ∀ i x, d i (d (i+1) x) = 0
  d_act : ∀ i x, d i ((act (i+1)).act x) = (act i).act (d i x)

namespace InvolutiveChains

attribute [local instance high] Submodule.module Submodule.Quotient.module

variable (C : InvolutiveChains)

abbrev kerD (i : ℕ) := LinearMap.ker (C.d i)
abbrev imD (i : ℕ) := LinearMap.range (C.d i)
abbrev bdInKer (i : ℕ) : Submodule ℤ (C.kerD i) := (C.imD (i+1)).comap (C.kerD i).subtype

def kerAct (i : ℕ) : InvolutionModule (C.kerD i) :=
  restrictAction (t := C.act (i+1)) (C.kerD i) (fun x hx => show C.d i _ = 0 by
    rw [C.d_act, show C.d i x = 0 from hx, map_zero])

def imAct (i : ℕ) : InvolutionModule (C.imD i) :=
  restrictAction (t := C.act i) (C.imD i) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(C.act (i+1)).act x, C.d_act i x⟩)

def homAct (i : ℕ) : InvolutionModule (C.kerD i ⧸ C.bdInKer i) :=
  quotientAction (t := C.kerAct i) (C.bdInKer i) (by
    rintro x ⟨y, hy⟩
    exact ⟨(C.act (i+2)).act y, by rw [C.d_act, hy]; rfl⟩)

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
def chainData (C : InvolutiveChains) : TateChainData where
  term i := C.group (i+1)
  cycle i := ModuleCat.of ℤ (C.kerD i)
  image i := ModuleCat.of ℤ (C.imD i)
  hom i := ModuleCat.of ℤ (C.kerD i ⧸ C.bdInKer i)
  termAct i := C.act (i+1)
  cycleAct := C.kerAct
  imageAct := C.imAct
  homAct := C.homAct
  chainSES i := {
    incl := (C.kerD i).subtype
    proj := (C.d i).rangeRestrict
    incl_act := fun _ => rfl
    proj_act := fun x => Subtype.ext (C.d_act i x)
    injective := Subtype.val_injective
    surjective := (C.d i).surjective_rangeRestrict
    exactAt := fun z => by
      constructor
      · intro hz
        exact ⟨⟨z, congrArg Subtype.val hz⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact Subtype.ext x.property }
  homSES i := {
    incl := (C.imD (i+1)).subtype.codRestrict (C.kerD i) (by
      rintro ⟨_, x, rfl⟩
      exact C.d_squared i x)
    proj := (C.bdInKer i).mkQ
    incl_act := fun _ => rfl
    proj_act := fun _ => rfl
    injective := fun _ _ h => Subtype.ext (congrArg (fun z : C.kerD i => z.val) h)
    surjective := (C.bdInKer i).mkQ_surjective
    exactAt := fun z => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hz => ⟨⟨z.val, hz⟩, rfl⟩, fun ⟨x,hx⟩ =>
        hx ▸ (show x.val ∈ C.imD (i+1) from x.property)⟩ }

end InvolutiveChains

theorem acyclic_of_subsingleton (t : InvolutionModule A) (h : Subsingleton A) :
    TateAcyclic t := fun _ _ _ => ⟨0, h.elim _ _⟩

/-- The three forms of the relative homology sequence when the absolute homology
is concentrated in degree `m` and the subcomplex homology in degree `d`. -/
structure RelativeHomologyData (Q : TateChainData) (m d : ℕ)
    (top : InvolutionModule A) (fixed : InvolutionModule B) where
  away : ∀ i, i ≠ m → i ≠ d+1 → Subsingleton (Q.hom i)
  separated : d+1 < m → EquivariantlyIsomorphic (Q.homAct m) top ∧
    EquivariantlyIsomorphic (Q.homAct (d+1)) fixed
  adjacent : d+1 = m → TateSES top (Q.homAct m) fixed
  coincident : d = m → TateSES fixed top (Q.homAct m)

theorem relative_tate_card (Q : TateChainData) (m d : ℕ) (hd : d ≤ m)
    (ht : ∀ i, TateAcyclic (Q.termAct i))
    (h₀ : Subsingleton (Q.image 0)) (hend : Subsingleton (Q.image (m+1)))
    (data : RelativeHomologyData Q m d a b) (p : Bool) :
    Nat.card (Tate a p) = Nat.card (Tate b (if Even (m-d) then p else !p)) := by
  have hbot := acyclic_of_subsingleton (Q.imageAct 0) h₀
  have htop := acyclic_of_subsingleton (Q.imageAct (m+1)) hend
  have hone (h : m ≤ d+1) := Q.one_degree ht hbot m (fun j hj =>
    acyclic_of_subsingleton _ (data.away j (by omega) (by omega))) htop
  rcases lt_trichotomy (d+1) m with h | h | h
  · obtain ⟨hm, he⟩ := data.separated h
    let n := m - (d+2)
    have hm' : d+1+1+n = m := by dsimp [n]; omega
    have hs := Q.two_degrees ht hbot (d+1) n
      (fun j hj => acyclic_of_subsingleton _ (data.away j (by omega) (by omega)))
      (fun j h₁ h₂ => acyclic_of_subsingleton _ (data.away j (by omega) (by omega)))
      (by rwa [hm']) p
    rw [hm'] at hs
    obtain ⟨f⟩ := tate_congr hm p
    obtain ⟨g⟩ := tate_congr he (if Even n then p else !p)
    have hp : Even (m-d) ↔ Even n := by
      rw [show m-d = n+2 by omega, Nat.even_add]
      simp
    simpa only [hp] using (Nat.card_congr f).symm.trans (hs.trans (Nat.card_congr g))
  · have hs := tate_shift (data.adjacent h) (hone (by omega)) (!p)
    obtain ⟨f⟩ := hs
    have hn : m-d = 1 := by omega
    simpa [hn] using (Nat.card_congr f).symm
  · have he : d = m := by omega
    obtain ⟨f⟩ := tate_inclusion (data.coincident he) (hone (by omega)) p
    simpa [he] using (Nat.card_congr f).symm

end BoundedComplex

section Subdivision

variable {V W : Type*} [LinearOrder V] [LinearOrder W]
variable {X : Finset (Finset V)}

/-- Barycentric simplices are finite inclusion chains of nonempty original faces. -/
noncomputable def subdivision (X : Finset (Finset V)) : Finset (Finset (Finset V)) := by
  classical
  exact (X.erase ∅).powerset.filter (fun f => ∀ s ∈ f, ∀ t ∈ f, s ⊆ t ∨ t ⊆ s)

theorem mem_subdivision (f : Finset (Finset V)) :
    f ∈ subdivision X ↔ f ⊆ X.erase ∅ ∧ ∀ s ∈ f, ∀ t ∈ f, s ⊆ t ∨ t ⊆ s := by
  classical
  simp only [subdivision, Finset.mem_filter, Finset.mem_powerset]

theorem subdivision_isComplex (X : Finset (Finset V)) : IsComplex (subdivision X) := by
  constructor
  · simp [mem_subdivision]
  · intro f hf e he
    obtain ⟨hX, hc⟩ := (mem_subdivision _).mp hf
    exact (mem_subdivision _).mpr ⟨he.trans hX, fun s hs t ht => hc s (he hs) t (he ht)⟩

def subdivisionAction (g : SimplicialInvolution X) : SimplicialInvolution (subdivision X) where
  perm := g.perm.finsetCongr
  twice s := by
    ext x
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
    have he : g.perm.symm = g.perm := Equiv.ext fun v => by
      apply g.perm.injective
      rw [Equiv.apply_symm_apply, g.twice]
    simp [he, g.twice x]
  preserves f hf := by
    classical
    obtain ⟨hX, hc⟩ := (mem_subdivision _).mp hf
    apply (mem_subdivision _).mpr
    constructor
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨hne, hsX⟩ := Finset.mem_erase.mp (hX hs)
      exact Finset.mem_erase.mpr ⟨by simpa using hne, g.preserves s hsX⟩
    · intro s hs t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
      change u.map _ ⊆ v.map _ ∨ v.map _ ⊆ u.map _
      simpa only [Finset.map_subset_map] using hc u hu v hv

theorem stable_flag_iff_pointwise (g : SimplicialInvolution X) {f : Finset (Finset V)}
    (hf : f ∈ subdivision X) :
    f.map (subdivisionAction g).perm.toEmbedding = f ↔
      ∀ s ∈ f, s.map g.perm.toEmbedding = s := by
  constructor
  · intro h s hs
    have hs' : s.map g.perm.toEmbedding ∈ f := by
      rw [← h]
      exact Finset.mem_map.mpr ⟨s, hs, rfl⟩
    rcases ((mem_subdivision _).mp hf).2 _ hs' _ hs with hle | hle
    · exact Finset.eq_of_subset_of_card_le hle (by simp)
    · exact (Finset.eq_of_subset_of_card_le hle (by simp)).symm
  · intro h
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
      change t.map _ ∈ f
      rwa [h t ht]
    · intro hs
      exact Finset.mem_map.mpr ⟨s, hs, h s hs⟩

private theorem orientation_of_pointwise_fixed (g : SimplicialInvolution X)
    (f : Finset V) (h : ∀ s ∈ f, g.perm s = s) : orientation g f = 1 := by
  unfold orientation
  apply Finset.prod_eq_one
  intro s hs'
  apply Finset.prod_eq_one
  intro t ht
  unfold inversionFactor
  rw [h _ hs', h _ ht]
  split_ifs with hab
  · exact (lt_asymm hab.1 hab.2).elim
  · rfl

theorem stable_flag_orientation (g : SimplicialInvolution X) [LinearOrder (Finset V)]
    {f : Finset (Finset V)} (hf : f ∈ subdivision X)
    (hs : f.map (subdivisionAction g).perm.toEmbedding = f) :
    orientation (subdivisionAction g) f = 1 :=
  orientation_of_pointwise_fixed _ _ ((stable_flag_iff_pointwise g hf).mp hs)

noncomputable def fixedSubdivision (g : SimplicialInvolution X) : Finset (Finset (Finset V)) := by
  classical
  exact (subdivision X).filter (fun f => f.map (subdivisionAction g).perm.toEmbedding = f)

theorem mem_fixedSubdivision (g : SimplicialInvolution X) (f : Finset (Finset V)) :
    f ∈ fixedSubdivision g ↔
      f ∈ subdivision X ∧ ∀ s ∈ f, s.map g.perm.toEmbedding = s := by
  classical
  rw [fixedSubdivision, Finset.mem_filter]
  exact and_congr_right fun hf => stable_flag_iff_pointwise g hf

theorem fixedSubdivision_isComplex (g : SimplicialInvolution X) :
    IsComplex (fixedSubdivision g) := by
  constructor
  · exact (mem_fixedSubdivision _ _).mpr ⟨(subdivision_isComplex X).1, by simp⟩
  · intro f hf e he
    obtain ⟨hf, hp⟩ := (mem_fixedSubdivision _ _).mp hf
    exact (mem_fixedSubdivision _ _).mpr ⟨(subdivision_isComplex X).2 _ hf _ he,
      fun s hs => hp s (he hs)⟩

private abbrev Flags (P : Type*) [PartialOrder P] :=
  {f : Finset P // ∀ s ∈ f, ∀ t ∈ f, s ≤ t ∨ t ≤ s}

private abbrev RestrictedFlags {P : Type*} [PartialOrder P] (q : P → Prop) :=
  {f : Finset P // (∀ s ∈ f, q s) ∧ ∀ s ∈ f, ∀ t ∈ f, s ≤ t ∨ t ≤ s}

private def mapFlags {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    Flags P → Flags Q := fun f => ⟨f.val.map e.toEquiv.toEmbedding, by
  intro s hs t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
  exact (f.property u hu v hv).imp (fun h => e.monotone h) (fun h => e.monotone h)⟩

private def flagsCongr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    Flags P ≃o Flags Q where
  toFun := mapFlags e
  invFun := mapFlags e.symm
  left_inv f := Subtype.ext (e.toEquiv.finsetCongr.left_inv f.val)
  right_inv f := Subtype.ext (e.toEquiv.finsetCongr.right_inv f.val)
  map_rel_iff' := Finset.map_subset_map

private noncomputable def forgetFlagSubtype {P : Type*} [PartialOrder P] (q : P → Prop) :
    Flags {s // q s} ≃o RestrictedFlags q := by
  classical
  exact {
    toFun := fun f => ⟨f.val.map (Function.Embedding.subtype q),
      fun s hs => f.val.property_of_mem_map_subtype hs, by
        intro s hs t ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hs
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
        exact f.property u hu v hv⟩
    invFun := fun f => ⟨f.val.subtype q, fun s hs t ht =>
      f.property.2 s.val (Finset.mem_subtype.mp hs) t.val (Finset.mem_subtype.mp ht)⟩
    left_inv := fun f => Subtype.ext (by ext s; simp [Finset.mem_subtype, s.property])
    right_inv := fun f => Subtype.ext (Finset.subtype_map_of_mem f.property.1)
    map_rel_iff' := Finset.map_subset_map }

private def facePredicateCongr {P : Type*} {q r : Finset P → Prop}
    (h : ∀ f, q f ↔ r f) : {f // q f} ≃o {f // r f} where
  toFun := fun f => ⟨f.val, (h _).mp f.property⟩
  invFun := fun f => ⟨f.val, (h _).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem subdivision_predicate (X : Finset (Finset V)) (f : Finset (Finset V)) :
    f ∈ subdivision X ↔
      (∀ s ∈ f, s ∈ X ∧ s.Nonempty) ∧ ∀ s ∈ f, ∀ t ∈ f, s ⊆ t ∨ t ⊆ s := by
  rw [mem_subdivision]
  apply and_congr_left'
  constructor
  · intro h s hs
    obtain ⟨hne, hsX⟩ := Finset.mem_erase.mp (h hs)
    exact ⟨hsX, Finset.nonempty_iff_ne_empty.mpr hne⟩
  · intro h s hs
    obtain ⟨hsX, hne⟩ := h s hs
    exact Finset.mem_erase.mpr ⟨hne.ne_empty, hsX⟩

theorem fixed_flags_iso {K : Finset (Finset W)} (g : SimplicialInvolution X)
    (hk : PresentsFixedComplex g K) :
    Nonempty ({f // f ∈ subdivision K} ≃o {f // f ∈ fixedSubdivision g}) := by
  obtain ⟨e⟩ := hk.2
  have hfixed (f : Finset (Finset V)) : f ∈ fixedSubdivision g ↔
      (∀ s ∈ f, s ∈ X ∧ s.Nonempty ∧ s.map g.perm.toEmbedding = s) ∧
        ∀ s ∈ f, ∀ t ∈ f, s ⊆ t ∨ t ⊆ s := by
    rw [mem_fixedSubdivision, subdivision_predicate]
    grind
  exact ⟨(facePredicateCongr (subdivision_predicate K)).trans
    ((forgetFlagSubtype _).symm.trans ((flagsCongr e).trans
      ((forgetFlagSubtype _).trans (facePredicateCongr hfixed).symm)))⟩

end Subdivision

section Boundary

variable {V : Type*} [LinearOrder V] {X : Finset (Finset V)}

private theorem sign_delete_pair (s : Finset V) {v w : V} (hv : v ∈ s) (hw : w ∈ s)
    (hne : v ≠ w) : sign (s.erase v) w * sign s v = -(sign (s.erase w) v * sign s w) := by
  have peel (a b : V) (ha : a ∈ s) :
      sign s b = (if a < b then (-1:ℤ) else 1) * sign (s.erase a) b := by
    simp only [LLLATL.sign_as_prod]
    exact (Finset.mul_prod_erase _ _ ha).symm
  have hv' := peel v w hv
  have hw' := peel w v hw
  rcases lt_or_gt_of_ne hne with h | h <;>
    simp [h, h.asymm] at hv' hw' <;> rw [hv', hw'] <;> ring

private theorem cancel_deleted_pairs (s : Finset V) (f : V → V → ℤ)
    (h : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → f v w = -f w v) :
    ∑ v ∈ s, ∑ w ∈ s.erase v, f v w = 0 := by
  let g v w := if v = w then 0 else f v w
  have expand (v) (hv : v ∈ s) : ∑ w ∈ s.erase v, f v w = ∑ w ∈ s, g v w := by
    rw [← Finset.add_sum_erase s (g v) hv]
    simp only [g, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun w hw => (ite_eq_right (Finset.ne_of_mem_erase hw).symm).symm
  rw [Finset.sum_congr rfl expand]
  have hneg : ∑ v ∈ s, ∑ w ∈ s, g v w = -∑ v ∈ s, ∑ w ∈ s, g v w := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases e : w = v
    · simp [g,e]
    · simpa [g,e,Ne.symm e] using h w hw v hv e
  omega

private theorem bd_matrix_squared (hX : IsComplex X) {k j i : ℤ} (hkj : k = j+1)
    (s : faces X k) (t : faces X i) :
    ∑ u : faces X j, bdMatrix X j i t u * bdMatrix X k j u s = 0 := by
  classical
  let term (v w : V) := if (s.val.erase v).erase w = t.val then sign (s.val.erase v) w * sign s.val v else 0
  have hcol (u : faces X j) : bdMatrix X k j u s =
      ∑ v ∈ s.val, if s.val.erase v = u.val then sign s.val v else 0 := rfl
  simp_rw [hcol, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ v ∈ s.val, ∑ w ∈ s.val.erase v, term v w
  · apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hsX, hs⟩ := Finset.mem_filter.mp s.property
    let r : faces X j := ⟨s.val.erase v, Finset.mem_filter.mpr
      ⟨hX.2 _ hsX _ (Finset.erase_subset _ _), by
        rw [Finset.card_erase_of_mem hv]
        have : 0 < s.val.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega⟩⟩
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left (show s.val.erase v = r.val from rfl)]
      change (∑ w ∈ s.val.erase v, if (s.val.erase v).erase w = t.val then sign (s.val.erase v) w else 0)
          * sign s.val v = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : (s.val.erase v).erase w = t.val <;> simp [term, hw]
    · intro r' _ hr
      have hne : s.val.erase v ≠ r'.val := fun h => hr (Subtype.ext h.symm)
      simp [hne]
    · simp
  · apply cancel_deleted_pairs
    intro v hv w hw hvw
    unfold term
    rw [show (s.val.erase v).erase w = (s.val.erase w).erase v by
      ext x; simp [and_left_comm]]
    split_ifs
    · exact sign_delete_pair s.val hv hw hvw
    · simp

theorem bd_squared (hX : IsComplex X) {k j i : ℤ} (hkj : k = j+1) (x : Chains X k) :
    bd X j i (bd X k j x) = 0 := by
  funext t
  change (∑ u, bdMatrix X j i t u * (∑ s, bdMatrix X k j u s * x s)) = 0
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [← Finset.sum_mul, bd_matrix_squared hX hkj, zero_mul]

end Boundary

section RelativeChains

variable {V : Type} [LinearOrder V] {X : Finset (Finset V)}

/-- Coordinates outside the stable simplices, i.e. representatives of the relative chains
when the stable simplices form a subcomplex. -/
def movingChains (g : SimplicialInvolution X) (i : ℤ) : Submodule ℤ (Chains X i) where
  carrier := {z | ∀ s, facePerm g i s = s → z s = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy s hs; change x s + y s = 0; rw [hx s hs, hy s hs, add_zero]
  smul_mem' := by intro r x hx s hs; simp [hx s hs]

def movingAction (g : SimplicialInvolution X) (i : ℤ) : InvolutionModule (movingChains g i) where
  act := (chainAction g i).restrict (by
    intro x hx s hs
    change orientation g s.val * x (facePerm g i s) = 0
    rw [hs, hx _ hs, mul_zero])
  twice x := Subtype.ext (LLLATL.chainAction_twice g i x.val)

/-- A choice of one face from each two-element orbit cuts out half the coordinates. -/
private noncomputable def cutMoving (g : SimplicialInvolution X) (i : ℤ) :
    movingChains g i →ₗ[ℤ] movingChains g i := by
  classical
  let key := Fintype.equivFin (faces X i)
  let take (s : faces X i) := key s < key (facePerm g i s)
  exact {
    toFun := fun x => ⟨fun s => if take s then x.val s else 0,
      by intro s hs; simp [take, hs]⟩
    map_add' := by intro x y; apply Subtype.ext; funext s; by_cases h : take s <;> simp [h]
    map_smul' := by intro r x; apply Subtype.ext; funext s; by_cases h : take s <;> simp [h] }

private theorem cut_complement (g : SimplicialInvolution X) (i : ℤ) (x : movingChains g i) :
    cutMoving g i x + (movingAction g i).act (cutMoving g i ((movingAction g i).act x)) = x := by
  classical
  let key := Fintype.equivFin (faces X i)
  let f := facePerm g i
  apply Subtype.ext
  funext s
  change (if key s < key (f s) then x.val s else 0) +
    orientation g s.val * (if key (f s) < key (f (f s)) then chainAction g i x.val (f s) else 0) =
    x.val s
  rw [show f (f s) = s from LLLATL.facePerm_twice g i s]
  rcases lt_trichotomy (key s) (key (f s)) with h | h | h
  · simp [h, h.asymm]
  · have hfix : f s = s := key.injective h.symm
    simp [hfix, x.property s hfix]
  · simp only [h, h.asymm, ↓reduceIte, zero_add]
    exact congrFun (LLLATL.chainAction_twice g i x.val) s

theorem moving_acyclic (g : SimplicialInvolution X) (i : ℤ) : TateAcyclic (movingAction g i) := by
  intro p x hx
  have h := cut_complement g i x
  have he := (tateD_eq_zero_iff p x).mp hx
  refine ⟨cutMoving g i x, ?_⟩
  cases p
  · change (movingAction g i).act x = -x at he
    rw [he, map_neg, map_neg] at h
    exact (sub_eq_add_neg _ _).trans h
  · change (movingAction g i).act x = x at he
    rw [he] at h
    exact h

noncomputable def movingProj (g : SimplicialInvolution X) (i : ℤ) :
    Chains X i →ₗ[ℤ] movingChains g i := by
  classical
  exact {
    toFun := fun x => ⟨fun s => if facePerm g i s = s then 0 else x s, by intro s hs; simp [hs]⟩
    map_add' := by
      intro x y; apply Subtype.ext; funext s; by_cases h : facePerm g i s = s <;> simp [h]
    map_smul' := by
      intro r x; apply Subtype.ext; funext s; by_cases h : facePerm g i s = s <;> simp [h] }

private theorem movingProj_act (g : SimplicialInvolution X) (i : ℤ) (x : Chains X i) :
    movingProj g i (chainAction g i x) = (movingAction g i).act (movingProj g i x) := by
  classical
  apply Subtype.ext
  funext s
  let f := facePerm g i
  change (if f s = s then 0 else orientation g s.val * x (f s)) =
    orientation g s.val * (if f (f s) = f s then 0 else x (f s))
  by_cases hs : f s = s <;> simp [f.injective.eq_iff, hs]

private def WithoutInversions (g : SimplicialInvolution X) :=
  ∀ s ∈ X, s.map g.perm.toEmbedding = s → ∀ v ∈ s, g.perm v = v

private theorem bd_fixed_to_moving (g : SimplicialInvolution X) (hg : WithoutInversions g)
    {i j : ℤ} (s : faces X i) (t : faces X j) (hs : facePerm g i s = s)
    (ht : facePerm g j t ≠ t) : bdMatrix X i j t s = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  refine ite_eq_right (fun h => ht ?_)
  apply Subtype.ext
  change t.val.map g.perm.toEmbedding = t.val
  have hsub : t.val ⊆ s.val := h ▸ Finset.erase_subset v s.val
  have hfix := hg _ (Finset.mem_filter.mp s.property).1 (congrArg Subtype.val hs)
  ext w
  constructor
  · rintro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    change g.perm u ∈ t.val
    rwa [hfix _ (hsub hu)]
  · intro hw
    exact Finset.mem_map.mpr ⟨w, hw, hfix _ (hsub hw)⟩

private theorem movingProj_bd (g : SimplicialInvolution X) (hg : WithoutInversions g)
    (i j : ℤ) (x : Chains X i) :
    movingProj g j (bd X i j (movingProj g i x).val) = movingProj g j (bd X i j x) := by
  classical
  apply Subtype.ext
  funext t
  change (if facePerm g j t = t then 0 else
      ∑ s, bdMatrix X i j t s * (if facePerm g i s = s then 0 else x s)) =
    (if facePerm g j t = t then 0 else ∑ s, bdMatrix X i j t s * x s)
  split_ifs with ht
  · rfl
  · apply Finset.sum_congr rfl
    intro s _
    by_cases hs : facePerm g i s = s
    · simp [hs, bd_fixed_to_moving g hg s t hs ht]
    · simp [hs]

attribute [local instance high] Submodule.module

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
private noncomputable def movingComplex (g : SimplicialInvolution X)
    (hX : IsComplex X) (hg : WithoutInversions g) : InvolutiveChains where
  group n := ModuleCat.of ℤ (movingChains g ((n:ℤ)-2))
  act n := movingAction g _
  d n := (movingProj g _).comp ((bd X _ _).comp (movingChains g _).subtype)
  d_squared n x := by
    change movingProj g _ (bd X _ _ (movingProj g _ (bd X _ _ x.val)).val) = 0
    rw [movingProj_bd g hg, bd_squared hX (by push_cast; omega), map_zero]
  d_act n x := by
    change movingProj g _ (bd X _ _ (chainAction g _ x.val)) = _
    rw [chainAction_boundary, movingProj_act]
    rfl

noncomputable def relativeChains (g : SimplicialInvolution X) [LinearOrder (Finset V)] :
    InvolutiveChains :=
  movingComplex (subdivisionAction g) (subdivision_isComplex X)
    (fun _ hf hs => (stable_flag_iff_pointwise g hf).mp hs)

theorem relative_terms_acyclic (g : SimplicialInvolution X) [LinearOrder (Finset V)] (i : ℕ) :
    TateAcyclic ((relativeChains g).chainData.termAct i) := moving_acyclic (subdivisionAction g) _

theorem relative_bottom (g : SimplicialInvolution X) [LinearOrder (Finset V)] :
    Subsingleton ((relativeChains g).chainData.image 0) := by
  have he (s : faces (subdivision X) ((0:ℤ)-2)) : False := by
    have hs := (Finset.mem_filter.mp s.property).2
    omega
  constructor
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun s => (he s).elim

theorem subdivision_card_bound {f : Finset (Finset V)} (hf : f ∈ subdivision X) :
    f.card ≤ X.sup Finset.card := by
  have h := (mem_subdivision _).mp hf
  have hp {s : Finset V} (hs : s ∈ f) : 0 < s.card ∧ s.card ≤ X.sup Finset.card := by
    obtain ⟨hne, hsX⟩ := Finset.mem_erase.mp (h.1 hs)
    exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), Finset.le_sup hsX⟩
  rw [← Finset.card_range (X.sup Finset.card)]
  apply Finset.card_le_card_of_injOn (fun s => s.card-1)
  · intro s hs
    apply Finset.mem_range.mpr
    have := hp hs
    change s.card - 1 < X.sup Finset.card
    omega
  · intro s hs t ht hh
    have := hp hs
    have := hp ht
    change s.card-1 = t.card-1 at hh
    rcases h.2 s hs t ht with hst | hts
    · exact Finset.eq_of_subset_of_card_le hst (by omega)
    · exact (Finset.eq_of_subset_of_card_le hts (by omega)).symm

theorem relative_top (g : SimplicialInvolution X) [LinearOrder (Finset V)] (m : ℤ)
    (hm : dim X = m) (hm₀ : -1 ≤ m) :
    Subsingleton ((relativeChains g).chainData.image ((m+1).toNat+1)) := by
  let n := (m+1).toNat+1
  have he (s : faces (subdivision X) ((↑(n+1) : ℤ)-2)) : False := by
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
    have := subdivision_card_bound hs
    change ((X.sup Finset.card : ℕ) : ℤ)-1 = m at hm
    dsimp [n] at hc
    omega
  have hz (x : (relativeChains g).group (n+1)) : x = 0 :=
    Subtype.ext (funext fun s => (he s).elim)
  constructor
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  exact Subtype.ext (congrArg ((relativeChains g).d n) ((hz x).trans (hz y).symm))

end RelativeChains

def trivialAction (M : Type*) [AddCommGroup M] [Module ℤ M] : InvolutionModule M where
  act := LinearMap.id
  twice _ := rfl

theorem trivial_tate_card {M : Type*} [AddCommGroup M] [Module ℤ M] {N : ℕ}
    (h : Nonempty (M ≃ₗ[ℤ] (Fin N → ℤ))) (p : Bool) :
    Nat.card (Tate (trivialAction M) p) = 2 ^ (if p then N else 0) := by
  obtain ⟨e⟩ := h
  let : Unique ((Fin 0 → ℤ) × (Fin 0 → ℤ) × (Fin 0 → ℤ)) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  let drop : Blocks N 0 0 ≃ₗ[ℤ] (Fin N → ℤ) := LinearEquiv.prodUnique
  have he : EquivariantlyIsomorphic (trivialAction M) (normalAction N 0 0) := by
    refine ⟨e.trans drop.symm, fun x => drop.injective ?_⟩
    rfl
  obtain ⟨hp, hn⟩ := normal_multiplicities he
  cases p
  · exact hn
  · exact hp

namespace Carrier

noncomputable section
-- The proofs of this section need the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators
variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-- All augmented simplicial chains, with the grading recorded by face cardinality. -/
abbrev Total (V : Type) := Finset V →₀ ℤ
def cell (s : Finset V) : Total V := Finsupp.single s 1
abbrev spanCells (S : Set (Finset V)) := Finsupp.supported ℤ ℤ S

private theorem cell_mem {s : Finset V} {S : Set (Finset V)} (h : s ∈ S) :
    cell s ∈ spanCells S := Finsupp.single_mem_supported ℤ 1 h

private theorem map_cells {M : Type*} [AddCommGroup M] [Module ℤ M]
    (L : Total V →ₗ[ℤ] M) {S : Set (Finset V)} (T : Submodule ℤ M)
    (h : ∀ s ∈ S, L (cell s) ∈ T) {z : Total V} (hz : z ∈ spanCells S) : L z ∈ T := by
  have hle : spanCells S ≤ T.comap L := by
    change Finsupp.supported ℤ ℤ S ≤ T.comap L
    rw [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.mpr (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)
  exact hle hz

private theorem agree_cells {M : Type*} [AddCommGroup M] [Module ℤ M]
    (L F : Total V →ₗ[ℤ] M) {S : Set (Finset V)} (h : ∀ s ∈ S, L (cell s) = F (cell s))
    {z : Total V} (hz : z ∈ spanCells S) : L z = F z := by
  apply sub_eq_zero.mp
  exact map_cells (L-F) ⊥ (fun s hs => sub_eq_zero.mpr (h s hs)) hz

private theorem map_ext {M : Type*} [AddCommGroup M] [Module ℤ M] (L F : Total V →ₗ[ℤ] M)
    (h : ∀ s, L (cell s) = F (cell s)) : L = F := by
  apply LinearMap.ext
  intro z
  exact agree_cells L F (S := Set.univ) (fun s _ => h s) (by simp [spanCells])

abbrev extend {M : Type*} [AddCommGroup M] [Module ℤ M] (f : Finset V → M) :=
  Finsupp.linearCombination ℤ f

@[simp] private theorem extend_cell {M : Type*} [AddCommGroup M] [hM : Module ℤ M]
    (f : Finset V → M) (s : Finset V) : extend f (cell s) = f s := by
  exact (Finsupp.linearCombination_single (v := f) ℤ (1 : ℤ) s).trans
    (hM.toDistribMulAction.toMulAction.one_smul (f s))

def boundary : Total V →ₗ[ℤ] Total V := extend fun s => ∑ v ∈ s, sign s v • cell (s.erase v)
@[simp] theorem boundary_cell (s : Finset V) :
    boundary (cell s) = ∑ v ∈ s, sign s v • cell (s.erase v) := extend_cell _ _

theorem boundary_boundary (z : Total V) : boundary (boundary z) = 0 := by
  have h : boundary.comp (boundary (V := V)) = 0 := by
    apply map_ext
    intro s
    simp only [LinearMap.comp_apply, boundary_cell, map_sum, map_smul,
      Finset.smul_sum, LinearMap.zero_apply, smul_smul]
    ext t
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
    apply cancel_deleted_pairs
    intro v hv w hw hvw
    have he : (s.erase v).erase w = (s.erase w).erase v := by ext x; simp [and_left_comm]
    rw [he, mul_comm (sign s v), sign_delete_pair s hv hw hvw, neg_mul, mul_comm (sign s w)]
  exact DFunLike.congr_fun h z

def cone (v : V) : Total V →ₗ[ℤ] Total V :=
  extend fun s => if v ∈ s then 0 else sign (insert v s) v • cell (insert v s)

@[simp] theorem cone_cell (v : V) (s : Finset V) : cone v (cell s) =
    if v ∈ s then 0 else sign (insert v s) v • cell (insert v s) := extend_cell _ _

private theorem sign_sq (s : Finset V) (v : V) : sign s v * sign s v = 1 := by
  simp [sign, ← mul_pow]

theorem boundary_cone (v : V) (z : Total V) : boundary (cone v z) + cone v (boundary z) = z := by
  have h : boundary.comp (cone v) + (cone v).comp boundary = LinearMap.id := by
    apply map_ext
    intro s
    change boundary (cone v (cell s)) + cone v (boundary (cell s)) = cell s
    rw [cone_cell, boundary_cell, map_sum]
    simp only [map_smul, cone_cell]
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv, map_zero, zero_add, Finset.sum_eq_single v]
      · simp only [Finset.notMem_erase, ↓reduceIte, Finset.insert_erase hv, smul_smul, sign_sq,
          one_smul]
      · intro w hw hne
        simp [Finset.mem_erase.mpr ⟨Ne.symm hne, hv⟩]
      · simp [hv]
    · rw [ite_eq_right hv, map_smul, boundary_cell, Finset.sum_insert hv,
        Finset.erase_insert hv, smul_add, smul_smul, sign_sq, one_smul, add_assoc]
      suffices hcancel : ∑ w ∈ s, sign (insert v s) v •
          (sign (insert v s) w • cell ((insert v s).erase w)) =
          -∑ w ∈ s, sign s w • (if v ∈ s.erase w then 0 else
            sign (insert v (s.erase w)) v • cell (insert v (s.erase w))) by
        rw [Finset.smul_sum, hcancel, neg_add_cancel, add_zero]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      have hne : w ≠ v := fun e => hv (e ▸ hw)
      have he : (insert v s).erase w = insert v (s.erase w) := by
        ext x; simp; grind
      have h₁ := sign_delete_pair (insert v s) (Finset.mem_insert_self v s)
        (Finset.mem_insert_of_mem hw) (Ne.symm hne)
      rw [Finset.erase_insert hv, he] at h₁
      have h₂ : sign (insert v s) v * sign (insert v s) w =
          -(sign s w * sign (insert v (s.erase w)) v) := by
        have h₃ := sign_sq (insert v s) w
        have h₄ := sign_sq s w
        linear_combination sign (insert v s) w * sign s w * h₁ -
          sign (insert v (s.erase w)) v * sign s w * h₃ -
          sign (insert v s) v * sign (insert v s) w * h₄
      have hn : v ∉ s.erase w := fun h => hv (Finset.mem_of_mem_erase h)
      rw [ite_eq_right hn, he, smul_smul, smul_smul, h₂, neg_smul]
  exact DFunLike.congr_fun h z

private theorem boundary_support (s : Finset V) :
    boundary (cell s) ∈ spanCells {t | t ⊂ s ∧ t.card + 1 = s.card} := by
  rw [boundary_cell]
  apply Submodule.sum_mem
  intro v hv
  apply Submodule.smul_mem
  exact cell_mem ⟨Finset.erase_ssubset hv, by
    rw [Finset.card_erase_of_mem hv]; have : 0 < s.card := Finset.card_pos.mpr ⟨v,hv⟩; omega⟩

private def fillCell (seed : Total W) (B : Total V →ₗ[ℤ] Total W) (k : ℤ)
    (raise : Finset V → Total W →ₗ[ℤ] Total W) (s : Finset V) : Total W :=
  if s = ∅ then seed else raise s (B (cell s) + k •
    ∑ v : s, sign s v.val • fillCell seed B k raise (s.erase v.val))
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem v.property

private def fill (seed : Total W) (B : Total V →ₗ[ℤ] Total W) (k : ℤ)
    (raise : Finset V → Total W →ₗ[ℤ] Total W) := extend (fillCell seed B k raise)

private theorem fill_empty (seed : Total W) (B : Total V →ₗ[ℤ] Total W) (k : ℤ)
    (raise : Finset V → Total W →ₗ[ℤ] Total W) :
    fill seed B k raise (cell ∅) = seed := by
  rw [fill, extend_cell, fillCell, ite_eq_left rfl]

private theorem fill_nonempty (seed : Total W) (B : Total V →ₗ[ℤ] Total W) (k : ℤ)
    (raise : Finset V → Total W →ₗ[ℤ] Total W) {s : Finset V} (hs : s.Nonempty) :
    fill seed B k raise (cell s) =
      raise s (B (cell s) + k • fill seed B k raise (boundary (cell s))) := by
  simp only [fill, extend_cell, boundary_cell, map_sum, map_smul]
  rw [fillCell, if_neg hs.ne_empty]
  rw [← Finset.sum_attach s (fun v => sign s v • fillCell seed B k raise (s.erase v))]
  simp only [Finset.attach_eq_univ]

private theorem fill_boundary {X : Finset (Finset V)} (hX : IsComplex X)
    (seed : Total W) (B : Total V →ₗ[ℤ] Total W) (k : ℤ)
    (raise : Finset V → Total W →ₗ[ℤ] Total W)
    (hseed : boundary seed = B (cell ∅))
    (hB : ∀ s ∈ X, boundary (B (cell s)) + k • B (boundary (cell s)) = 0)
    (hraise : ∀ s ∈ X, s.Nonempty → ∀ z, boundary z = 0 → boundary (raise s z) = z)
    (s : Finset V) (hs : s ∈ X) :
    boundary (fill seed B k raise (cell s)) =
      B (cell s) + k • fill seed B k raise (boundary (cell s)) := by
  let L := fill seed B k raise
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp [fill_empty, hseed]
    · rw [fill_nonempty seed B k raise hn]
      apply hraise s hs hn
      have h := agree_cells (boundary.comp L) (B + k • L.comp boundary)
        (S := {t | t ⊂ s ∧ t.card + 1 = s.card})
        (fun t ht => ih t ht.1 (hX.2 s hs t (Finset.ssubset_iff_subset_ne.mp ht.1).1))
        (boundary_support s)
      change boundary (L (boundary (cell s))) =
        B (boundary (cell s)) + k • L (boundary (boundary (cell s))) at h
      rw [boundary_boundary, map_zero, smul_zero, add_zero] at h
      rw [map_add, map_smul, h]
      exact hB s hs

/-- For each source simplex, a nested target subcomplex closed under coning at its chosen apex. -/
structure ConeCarrier (X : Finset (Finset V)) (Y : Finset (Finset W)) where
  fibre : Finset V → Set (Finset W)
  target : ∀ s ∈ X, fibre s ⊆ (Y : Set (Finset W))
  nested : ∀ s ∈ X, ∀ t ⊆ s, fibre t ⊆ fibre s
  empty : ∅ ∈ fibre ∅
  apex : ∀ s ∈ X, s.Nonempty → W
  insert_mem : ∀ s hs hn t, t ∈ fibre s → insert (apex s hs hn) t ∈ fibre s

private def raiser {X : Finset (Finset V)} {Y : Finset (Finset W)} (C : ConeCarrier X Y)
    (s : Finset V) : Total W →ₗ[ℤ] Total W :=
  if h : s ∈ X ∧ s.Nonempty then cone (C.apex s h.1 h.2) else 0

private theorem raiser_fills {X : Finset (Finset V)} {Y : Finset (Finset W)} (C : ConeCarrier X Y)
    (s : Finset V) (hs : s ∈ X) (hn : s.Nonempty) (z : Total W) (hz : boundary z = 0) :
    boundary (raiser C s z) = z := by
  simpa [raiser, hs, hn, hz] using boundary_cone (C.apex s hs hn) z

def Carried {X : Finset (Finset V)} {Y : Finset (Finset W)} (C : ConeCarrier X Y)
    (r : ℕ) (L : Total V →ₗ[ℤ] Total W) : Prop :=
  ∀ s ∈ X, L (cell s) ∈ spanCells {t | t ∈ C.fibre s ∧ t.card = s.card+r}

private theorem fill_carried {X : Finset (Finset V)} {Y : Finset (Finset W)}
    (C : ConeCarrier X Y) (hX : IsComplex X) (r : ℕ)
    (seed : Total W) (B : Total V →ₗ[ℤ] Total W) (k : ℤ)
    (hseed : seed ∈ spanCells {t | t ∈ C.fibre ∅ ∧ t.card = r})
    (hB : ∀ s ∈ X, B (cell s) ∈ spanCells {t | t ∈ C.fibre s ∧ t.card+1 = s.card+r}) :
    Carried C r (fill seed B k (raiser C)) := by
  intro s hs
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simpa only [fill_empty, Finset.card_empty, zero_add] using hseed
    · rw [fill_nonempty _ _ _ _ hn]
      apply map_cells (raiser C s) (S := {t | t ∈ C.fibre s ∧ t.card+1 = s.card+r})
      · intro t ht
        simp only [raiser, hs, hn, and_self, ↓reduceDIte, cone_cell]
        split
        · exact Submodule.zero_mem _
        · rename_i hv
          apply Submodule.smul_mem
          exact cell_mem ⟨C.insert_mem _ hs hn _ ht.1, by rw [Finset.card_insert_of_notMem hv]; exact ht.2⟩
      · apply Submodule.add_mem _ (hB s hs)
        apply Submodule.smul_mem
        apply map_cells _ _ (S := {t | t ⊂ s ∧ t.card+1 = s.card}) _ (boundary_support s)
        intro t ht
        have hts := (Finset.ssubset_iff_subset_ne.mp ht.1).1
        apply Finsupp.supported_mono (M := ℤ) (R := ℤ) _ (ih t ht.1 (hX.2 s hs t hts))
        intro u hu
        exact ⟨C.nested _ hs _ hts hu.1, by have := hu.2; have := ht.2; omega⟩

structure ChainMap (X : Finset (Finset V)) (Y : Finset (Finset W)) where
  lin : Total V →ₗ[ℤ] Total W
  grade : ∀ s ∈ X, lin (cell s) ∈ spanCells {t | t ∈ Y ∧ t.card = s.card}
  comm : ∀ s ∈ X, boundary (lin (cell s)) = lin (boundary (cell s))
  aug : lin (cell ∅) = cell ∅

variable {X : Finset (Finset V)} {Y : Finset (Finset W)} {Z : Finset (Finset U)}

def carrierMap (C : ConeCarrier X Y) (hX : IsComplex X) : ChainMap X Y where
  lin := fill (cell ∅) 0 1 (raiser C)
  aug := fill_empty ..
  comm s hs := by
    simpa using fill_boundary hX (cell ∅) 0 1 (raiser C) (by simp) (by simp)
      (raiser_fills C) s hs
  grade s hs := by
    have h := fill_carried C hX 0 (cell ∅) 0 1 (cell_mem ⟨C.empty, by simp⟩)
      (fun _ _ => Submodule.zero_mem _) s hs
    apply Finsupp.supported_mono _ h
    intro t ht
    exact ⟨C.target s hs ht.1, by simpa using ht.2⟩

theorem carrierMap_carried (C : ConeCarrier X Y) (hX : IsComplex X) :
    Carried C 0 (carrierMap C hX).lin :=
  fill_carried C hX 0 (cell ∅) 0 1 (cell_mem ⟨C.empty, by simp⟩)
    (fun _ _ => Submodule.zero_mem _)

def ChainMap.ident (X : Finset (Finset V)) : ChainMap X X where
  lin := LinearMap.id
  grade s hs := cell_mem ⟨hs, rfl⟩
  comm _ _ := rfl
  aug := rfl

def ChainMap.thenMap (F : ChainMap X Y) (G : ChainMap Y Z) : ChainMap X Z where
  lin := G.lin.comp F.lin
  aug := by simp [F.aug, G.aug]
  grade s hs := by
    apply map_cells G.lin _ _ (F.grade s hs)
    intro t ht
    apply Finsupp.supported_mono _ (G.grade t ht.1)
    exact fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  comm s hs := by
    change boundary (G.lin (F.lin (cell s))) = G.lin (F.lin (boundary (cell s)))
    rw [← F.comm s hs]
    apply agree_cells (boundary.comp G.lin) (G.lin.comp boundary) _ (F.grade s hs)
    exact fun t ht => G.comm t ht.1

theorem carrier_homotopy (C : ConeCarrier X Y) (hX : IsComplex X) (F G : ChainMap X Y)
    (hF : Carried C 0 F.lin) (hG : Carried C 0 G.lin) :
    ∃ H : Total V →ₗ[ℤ] Total W, Carried C 1 H ∧ ∀ s ∈ X,
      boundary (H (cell s)) + H (boundary (cell s)) = F.lin (cell s) - G.lin (cell s) := by
  let B := F.lin-G.lin
  refine ⟨fill 0 B (-1) (raiser C), fill_carried C hX 1 0 B (-1) (Submodule.zero_mem _) ?_, ?_⟩
  · intro s hs
    apply Submodule.sub_mem
    · simpa using hF s hs
    · simpa using hG s hs
  · intro s hs
    have h := fill_boundary hX (0 : Total W) B (-1) (raiser C)
      (by simp [B, F.aug, G.aug]) (by
        intro t ht
        change boundary (F.lin (cell t) - G.lin (cell t)) + (-1:ℤ) •
          (F.lin (boundary (cell t)) - G.lin (boundary (cell t))) = 0
        rw [map_sub, F.comm t ht, G.comm t ht, neg_one_smul, add_neg_cancel]) (raiser_fills C) s hs
    rw [h]
    simp [B]

private abbrev degree (X : Finset (Finset V)) (i : ℤ) :=
  spanCells (↑(faces X i) : Set (Finset V))

private noncomputable def coords (X : Finset (Finset V)) (i : ℤ) :
    degree X i ≃ₗ[ℤ] Chains X i :=
  (Finsupp.supportedEquivFinsupp (M := ℤ) (R := ℤ) _).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _)

private def encode (X : Finset (Finset V)) (i : ℤ) : Chains X i →ₗ[ℤ] Total V :=
  (degree X i).subtype.comp (coords X i).symm.toLinearMap

private def readChain (X : Finset (Finset V)) (i : ℤ) : Total V →ₗ[ℤ] Chains X i :=
  LinearMap.pi fun t => Finsupp.lapply t.val

private theorem encode_mem {i : ℤ} (x : Chains X i) : encode X i x ∈ degree X i :=
  ((coords X i).symm x).property

private theorem read_encode {i : ℤ} (x : Chains X i) : readChain X i (encode X i x) = x :=
  (coords X i).apply_symm_apply x

private theorem encode_read {i : ℤ} {x : Total V} (hx : x ∈ degree X i) :
    encode X i (readChain X i x) = x :=
  congrArg Subtype.val ((coords X i).symm_apply_apply ⟨x,hx⟩)

private theorem read_boundary {i j : ℤ} (x : Chains X i) :
    readChain X j (boundary (encode X i x)) = bd X i j x := by
  classical
  funext t
  change boundary (encode X i x) t.val = ∑ s, bdMatrix X i j t s * x s
  rw [boundary, Finsupp.linearCombination_apply_of_mem_supported ℤ (encode_mem x)]
  rw [← Finset.sum_attach]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  have he := congrFun (read_encode x) s
  change encode X i x s.val = x s at he
  rw [he, mul_comm]
  congr 1
  unfold bdMatrix
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : s.val.erase v = t.val <;> simp [cell, Finsupp.single_apply, h]

private theorem boundary_degree (hX : IsComplex X) {i j : ℤ} (hij : i = j+1)
    {z : Total V} (hz : z ∈ degree X i) : boundary z ∈ degree X j := by
  apply map_cells boundary _ _ hz
  intro s hs
  obtain ⟨hsX, hcard⟩ := Finset.mem_filter.mp hs
  apply Finsupp.supported_mono _ (boundary_support s)
  intro t ht
  exact Finset.mem_filter.mpr ⟨hX.2 s hsX t (Finset.ssubset_iff_subset_ne.mp ht.1).1,
    by have := ht.2; omega⟩

private theorem encode_boundary (hX : IsComplex X) {i j : ℤ} (hij : i = j+1) (x : Chains X i) :
    encode X j (bd X i j x) = boundary (encode X i x) := by
  rw [← read_boundary]
  exact encode_read (boundary_degree hX hij (encode_mem x))

private theorem map_degree (F : ChainMap X Y) {i : ℤ} {z : Total V} (hz : z ∈ degree X i) :
    F.lin z ∈ degree Y i := by
  apply map_cells F.lin _ _ hz
  intro s hs
  obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
  apply Finsupp.supported_mono _ (F.grade s hs)
  exact fun t ht => Finset.mem_filter.mpr ⟨ht.1, by rw [ht.2, hc]⟩

def ChainMap.onChains (F : ChainMap X Y) (i : ℤ) : Chains X i →ₗ[ℤ] Chains Y i :=
  (readChain Y i).comp (F.lin.comp (encode X i))

private theorem encode_onChains (F : ChainMap X Y) {i} (x : Chains X i) :
    encode Y i (F.onChains i x) = F.lin (encode X i x) := encode_read (map_degree F (encode_mem x))

theorem ChainMap.onChains_boundary (F : ChainMap X Y) (hX : IsComplex X) (i j : ℤ)
    (hij : i = j+1) (x : Chains X i) :
    F.onChains j (bd X i j x) = bd Y i j (F.onChains i x) := by
  rw [← read_boundary (j := j) (F.onChains i x), encode_onChains]
  change readChain Y j (F.lin (encode X j (bd X i j x))) = _
  rw [encode_boundary hX hij]
  apply congrArg (readChain Y j)
  exact agree_cells (F.lin.comp boundary) (boundary.comp F.lin)
    (fun s hs => (F.comm s (Finset.mem_filter.mp hs).1).symm) (encode_mem x)

def ChainMap.onCycles (F : ChainMap X Y) (hX : IsComplex X) (i : ℤ) :
    cycles X i →ₗ[ℤ] cycles Y i := ((F.onChains i).comp (cycles X i).subtype).codRestrict _ (by
  intro z
  change bd Y i (i-1) (F.onChains i z.val) = 0
  rw [← F.onChains_boundary hX _ _ (by omega), show bd X i (i-1) z.val = 0 from z.property, map_zero])

def ChainMap.onHom (F : ChainMap X Y) (hX : IsComplex X) (i : ℤ) :
    homology X i →ₗ[ℤ] homology Y i :=
  (boundariesInCycles X i).mapQ _ (F.onCycles hX i) (by
    rintro z ⟨w, hw⟩
    exact ⟨F.onChains (i+1) w, by
      rw [← F.onChains_boundary hX _ _ rfl, hw]; rfl⟩)

theorem onHom_ident (hX : IsComplex X) (i : ℤ) (x : homology X i) :
    (ChainMap.ident X).onHom hX i x = x := by
  obtain ⟨z, rfl⟩ := (boundariesInCycles X i).mkQ_surjective x
  apply congrArg (boundariesInCycles X i).mkQ
  exact Subtype.ext (read_encode z.val)

theorem onHom_comp (F : ChainMap X Y) (G : ChainMap Y Z) (hX : IsComplex X) (hY : IsComplex Y)
    (i : ℤ) (x : homology X i) :
    (F.thenMap G).onHom hX i x = G.onHom hY i (F.onHom hX i x) := by
  obtain ⟨z, rfl⟩ := (boundariesInCycles X i).mkQ_surjective x
  apply congrArg (boundariesInCycles Z i).mkQ
  apply Subtype.ext
  change readChain Z i (G.lin (F.lin (encode X i z.val))) =
    readChain Z i (G.lin (encode Y i (F.onChains i z.val)))
  rw [encode_onChains]

theorem same_carrier_onHom (C : ConeCarrier X Y) (hX : IsComplex X) (F G : ChainMap X Y)
    (hF : Carried C 0 F.lin) (hG : Carried C 0 G.lin) (i : ℤ) (x : homology X i) :
    F.onHom hX i x = G.onHom hX i x := by
  obtain ⟨H, hHC, hH⟩ := carrier_homotopy C hX F G hF hG
  obtain ⟨z, rfl⟩ := (boundariesInCycles X i).mkQ_surjective x
  change (boundariesInCycles Y i).mkQ (F.onCycles hX i z) =
    (boundariesInCycles Y i).mkQ (G.onCycles hX i z)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let u := encode X i z.val
  have hu := encode_mem z.val
  have hz : boundary u = 0 := by
    change boundary (encode X i z.val) = 0
    rw [← encode_boundary hX (i := i) (j := i-1) (by omega),
      show bd X i (i-1) z.val = 0 from z.property, map_zero]
  have heq : boundary (H u) + H (boundary u) = F.lin u - G.lin u := by
    exact agree_cells (boundary.comp H + H.comp boundary) (F.lin-G.lin)
      (fun s hs => hH s (Finset.mem_filter.mp hs).1) hu
  rw [hz, map_zero, add_zero] at heq
  have hdeg : H u ∈ degree Y (i+1) := by
    apply map_cells H _ _ hu
    intro s hs
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
    apply Finsupp.supported_mono _ (hHC s hs)
    intro t ht
    exact Finset.mem_filter.mpr ⟨C.target _ hs ht.1, by have := ht.2; omega⟩
  refine ⟨readChain Y (i+1) (H u), ?_⟩
  rw [← read_boundary, encode_read hdeg, heq, map_sub] <;> rfl

private theorem carried_trans {C : ConeCarrier X Y} {D : ConeCarrier Y Z} {E : ConeCarrier X Z}
    {L : Total V →ₗ[ℤ] Total W} {T : Total W →ₗ[ℤ] Total U}
    (hL : Carried C 0 L) (hT : Carried D 0 T)
    (h : ∀ s ∈ X, ∀ t ∈ C.fibre s, D.fibre t ⊆ E.fibre s) :
    Carried E 0 (T.comp L) := by
  intro s hs
  apply map_cells T _ _ (hL s hs)
  intro t ht
  apply Finsupp.supported_mono _ (hT t (C.target _ hs ht.1))
  exact fun u hu => ⟨h s hs t ht.1 hu.1, by simpa [ht.2] using hu.2⟩

private def simplexCarrier (hX : IsComplex X) : ConeCarrier X X where
  fibre s := {t | t ⊆ s}
  target _ hs := fun t ht => hX.2 _ hs _ ht
  nested _ _ _ h := fun _ ht => ht.trans h
  empty := Finset.Subset.rfl
  apex _ _ h := h.choose
  insert_mem _ _ hn _ ht := Finset.insert_subset hn.choose_spec ht

/-- A subdivision is carried by the original face that contains each flag. -/
structure SubdivisionModel (X : Finset (Finset V)) (Y : Finset (Finset W)) where
  cover : Finset W → Finset V
  cover_mem : ∀ f ∈ Y, cover f ∈ X
  cover_empty : cover ∅ = ∅
  cover_nonempty : ∀ f ∈ Y, f.Nonempty → (cover f).Nonempty
  mono : ∀ f ∈ Y, ∀ e ⊆ f, cover e ⊆ cover f
  bary : ∀ s ∈ X, s.Nonempty → W
  insert_bary : ∀ s hs hn f, f ∈ Y → cover f ⊆ s →
    insert (bary s hs hn) f ∈ Y ∧ cover (insert (bary s hs hn) f) ⊆ s

private def forward (P : SubdivisionModel X Y) (hY : IsComplex Y) : ConeCarrier X Y where
  fibre s := {t | t ∈ Y ∧ P.cover t ⊆ s}
  target _ _ := fun _ ht => ht.1
  nested _ _ _ h := fun _ ht => ⟨ht.1, ht.2.trans h⟩
  empty := ⟨hY.1, by rw [P.cover_empty]⟩
  apex := P.bary
  insert_mem _ hs hn _ ht := P.insert_bary _ hs hn _ ht.1 ht.2

private def backward (P : SubdivisionModel X Y) (hX : IsComplex X) : ConeCarrier Y X where
  fibre f := {s | s ⊆ P.cover f}
  target _ hf := fun _ ht => hX.2 _ (P.cover_mem _ hf) _ ht
  nested _ hf _ h := fun _ ht => ht.trans (P.mono _ hf _ h)
  empty := Finset.empty_subset _
  apex f hf hn := (P.cover_nonempty f hf hn).choose
  insert_mem _ hf hn _ ht := Finset.insert_subset (P.cover_nonempty _ hf hn).choose_spec ht

private def roundTrip (P : SubdivisionModel X Y) (hY : IsComplex Y) : ConeCarrier Y Y where
  fibre f := {t | t ∈ Y ∧ P.cover t ⊆ P.cover f}
  target _ _ := fun _ ht => ht.1
  nested _ hf _ h := fun _ ht => ⟨ht.1, ht.2.trans (P.mono _ hf _ h)⟩
  empty := ⟨hY.1, Finset.Subset.rfl⟩
  apex _ hf hn := P.bary _ (P.cover_mem _ hf) (P.cover_nonempty _ hf hn)
  insert_mem _ hf hn _ ht := P.insert_bary _ (P.cover_mem _ hf) (P.cover_nonempty _ hf hn) _ ht.1 ht.2

def modelEquiv (P : SubdivisionModel X Y) (hX : IsComplex X) (hY : IsComplex Y) (i : ℤ) :
    homology X i ≃ₗ[ℤ] homology Y i := by
  let C := forward P hY
  let D := backward P hX
  let F := carrierMap C hX
  let G := carrierMap D hY
  let f := F.onHom hX i
  let g := G.onHom hY i
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro y
    change f (g y) = y
    rw [← onHom_comp G F hY hX]
    apply Eq.trans _ (onHom_ident hY i y)
    apply same_carrier_onHom (roundTrip P hY)
    · exact carried_trans (carrierMap_carried D hY) (carrierMap_carried C hX)
        (fun _ _ _ ht _ hu => ⟨hu.1, hu.2.trans ht⟩)
    · exact fun s hs => cell_mem ⟨⟨hs, Finset.Subset.rfl⟩, by simp⟩
  · apply LinearMap.ext
    intro x
    change g (f x) = x
    rw [← onHom_comp F G hX hY]
    apply Eq.trans _ (onHom_ident hX i x)
    apply same_carrier_onHom (simplexCarrier hX)
    · exact carried_trans (carrierMap_carried C hX) (carrierMap_carried D hY)
        (fun _ _ _ ht _ hu => hu.trans ht.2)
    · exact fun s _ => cell_mem ⟨Finset.Subset.rfl, by simp⟩

private def unionFlag (f : Finset (Finset V)) := f.biUnion id

private theorem subset_unionFlag {s : Finset V} {f : Finset (Finset V)} (hs : s ∈ f) :
    s ⊆ unionFlag f := fun _ hx => Finset.mem_biUnion.mpr ⟨s, hs, hx⟩

private theorem unionFlag_mem {f : Finset (Finset V)} (hf : f ∈ subdivision X)
    (hn : f.Nonempty) : unionFlag f ∈ f := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image f Finset.card hn
  suffices unionFlag f = s by rwa [this]
  apply Finset.Subset.antisymm _ (subset_unionFlag hs)
  intro v hv
  obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hv
  rcases ((mem_subdivision _).mp hf).2 t ht s hs with h | h
  · exact h hv
  · rwa [Finset.eq_of_subset_of_card_le h (hmax t ht)]

def flagModel (X : Finset (Finset V)) [LinearOrder (Finset V)] (hX : IsComplex X) :
    SubdivisionModel X (subdivision X) where
  cover := unionFlag
  cover_empty := by simp [unionFlag]
  cover_mem f hf := by
    rcases f.eq_empty_or_nonempty with rfl | hn
    · simpa [unionFlag] using hX.1
    · exact (Finset.mem_erase.mp (((mem_subdivision _).mp hf).1 (unionFlag_mem hf hn))).2
  cover_nonempty _ hf hn := Finset.nonempty_iff_ne_empty.mpr
    (Finset.mem_erase.mp (((mem_subdivision _).mp hf).1 (unionFlag_mem hf hn))).1
  mono _ _ _ h := by
    intro x hx
    obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨s,h hs,hx⟩
  bary s _ _ := s
  insert_bary s hs hn f hf hfs := by
    have hvertex : s ∈ X.erase ∅ := Finset.mem_erase.mpr ⟨hn.ne_empty, hs⟩
    have hsmall : ∀ t ∈ f, t ⊆ s := fun t ht => (subset_unionFlag ht).trans hfs
    letI : DecidableEq (Finset V) := LinearOrder.toDecidableEq
    have hc := (mem_subdivision _).mp hf
    constructor
    · apply (mem_subdivision _).mpr
      refine ⟨Finset.insert_subset hvertex hc.1, ?_⟩
      intro u hu v hv
      rcases Finset.mem_insert.mp hu with rfl | huf <;> rcases Finset.mem_insert.mp hv with rfl | hvf
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inr (hsmall _ hvf)
      · exact Or.inl (hsmall _ huf)
      · exact hc.2 _ huf _ hvf
    · intro x hx
      have he : ∃ t ∈ insert s f, x ∈ t := Finset.mem_biUnion.mp hx
      obtain ⟨t,ht,hxt⟩ := he
      rcases Finset.mem_insert.mp ht with hts | htf
      · exact hts ▸ hxt
      · exact hsmall t htf hxt

def subdivisionEquiv (X : Finset (Finset V)) [LinearOrder (Finset V)] (hX : IsComplex X) (i : ℤ) :
    homology X i ≃ₗ[ℤ] homology (subdivision X) i :=
  modelEquiv (flagModel X hX) hX (subdivision_isComplex X) i

private def permutationMap (g : SimplicialInvolution X) : ChainMap X X where
  lin := extend fun s => orientation g s • cell (s.map g.perm.toEmbedding)
  aug := by simp [orientation]
  grade s hs := by
    rw [extend_cell]
    exact Submodule.smul_mem _ _ (cell_mem ⟨g.preserves s hs, Finset.card_map _⟩)
  comm s _ := by
    rw [extend_cell, map_smul, boundary_cell, boundary_cell, map_sum, Finset.smul_sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [map_smul, extend_cell, Finset.map_erase, Equiv.coe_toEmbedding, smul_smul]
    congr 1
    have h := LLLATL.erase_orientation g s v hv
    linear_combination sign s v * sign (s.map g.perm.toEmbedding) (g.perm v) * h -
      orientation g s * sign (s.map g.perm.toEmbedding) (g.perm v) * sign_sq s v +
      sign s v * orientation g (s.erase v) * sign_sq (s.map g.perm.toEmbedding) (g.perm v)

private theorem permutation_onChains (g : SimplicialInvolution X) (i : ℤ) (x : Chains X i) :
    (permutationMap g).onChains i x = chainAction g i x := by
  classical
  funext t
  let f := facePerm g i
  change (extend (fun s => orientation g s • cell (s.map g.perm.toEmbedding)) (encode X i x)) t.val =
    orientation g t.val * x (f t)
  rw [Finsupp.linearCombination_apply_of_mem_supported ℤ (encode_mem x), ← Finset.sum_attach]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (f t)]
  · have h := congrFun (read_encode x) (f t)
    change encode X i x (f t).val = x (f t) at h
    have ht : (f t).val.map g.perm.toEmbedding = t.val := congrArg Subtype.val (LLLATL.facePerm_twice g i t)
    rw [h]
    change x (f t) * (orientation g (t.val.map g.perm.toEmbedding) * _) = _
    simp [cell, Finsupp.single_apply, ht, LLLATL.orientation_map, mul_comm]
  · intro s _ hs
    have hn : s.val.map g.perm.toEmbedding ≠ t.val := by
      intro he
      apply hs
      apply f.injective
      exact (Subtype.ext he).trans (LLLATL.facePerm_twice g i t).symm
    simp [cell, Finsupp.single_apply, hn]
  · simp

private theorem permutation_onHom (g : SimplicialInvolution X) (hX : IsComplex X)
    (i : ℤ) (x : homology X i) :
    (permutationMap g).onHom hX i x = (homologyAction g i).act x := by
  obtain ⟨z, rfl⟩ := (boundariesInCycles X i).mkQ_surjective x
  apply congrArg (boundariesInCycles X i).mkQ
  exact Subtype.ext (permutation_onChains _ _ _)

private def precomposePerm (C : ConeCarrier X Y) (g : SimplicialInvolution X) : ConeCarrier X Y where
  fibre s := C.fibre (s.map g.perm.toEmbedding)
  target s hs := C.target _ (g.preserves s hs)
  nested s hs t h := C.nested _ (g.preserves s hs) _ (Finset.map_subset_map.mpr h)
  empty := by simpa using C.empty
  apex s hs hn := C.apex _ (g.preserves s hs) hn.map
  insert_mem s hs hn := C.insert_mem _ (g.preserves s hs) hn.map

theorem subdivision_equivariant (g : SimplicialInvolution X) [LinearOrder (Finset V)]
    (hX : IsComplex X) (i : ℤ) :
    EquivariantlyIsomorphic (homologyAction g i) (homologyAction (subdivisionAction g) i) := by
  let Y := subdivision X
  let hY := subdivision_isComplex X
  let P := flagModel X hX
  let C := forward P hY
  let F := carrierMap C hX
  let G := permutationMap g
  let S := permutationMap (subdivisionAction g)
  let E := precomposePerm C g
  refine ⟨subdivisionEquiv X hX i, fun x => ?_⟩
  change F.onHom hX i ((homologyAction g i).act x) =
    (homologyAction (subdivisionAction g) i).act (F.onHom hX i x)
  rw [← permutation_onHom g hX, ← permutation_onHom (subdivisionAction g) hY,
    ← onHom_comp, ← onHom_comp]
  apply same_carrier_onHom E
  · intro s hs
    change F.lin (G.lin (cell s)) ∈ _
    change F.lin (extend _ (cell s)) ∈ _
    rw [extend_cell, map_smul]
    apply Submodule.smul_mem
    change F.lin (cell (s.map g.perm.toEmbedding)) ∈
      spanCells {t | t ∈ C.fibre (s.map g.perm.toEmbedding) ∧ t.card = s.card+0}
    simpa only [Finset.card_map] using carrierMap_carried C hX _ (g.preserves s hs)
  · intro s hs
    apply map_cells S.lin _ _ (carrierMap_carried C hX s hs)
    intro t ht
    change extend _ (cell t) ∈ _
    rw [extend_cell]
    apply Submodule.smul_mem
    apply cell_mem
    have ht' : t ∈ Y ∧ unionFlag t ⊆ s := ht.1
    refine ⟨⟨(subdivisionAction g).preserves t ht'.1, ?_⟩, by simpa using ht.2⟩
    intro v hv
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
    exact (Finset.map_subset_map.mpr ((subset_unionFlag ha).trans ht'.2)) hv

private def faceImage (e : {s // s ∈ X} ≃o {s // s ∈ Y}) (s : Finset V) : Finset W :=
  if h : s ∈ X then (e ⟨s,h⟩).val else ∅

private theorem faceImage_empty (e : {s // s ∈ X} ≃o {s // s ∈ Y}) (hX : IsComplex X)
    (hY : IsComplex Y) : faceImage e ∅ = ∅ := by
  rw [faceImage, dif_pos hX.1]
  apply Finset.subset_empty.mp
  let b : {s // s ∈ Y} := ⟨∅,hY.1⟩
  have h : (⟨∅,hX.1⟩ : {s // s ∈ X}) ≤ e.symm b := Finset.empty_subset _
  exact (show e ⟨∅,hX.1⟩ ≤ b by simpa using e.monotone h)

private theorem faceImage_nonempty (e : {s // s ∈ X} ≃o {s // s ∈ Y})
    (hX : IsComplex X) (hY : IsComplex Y) {s : Finset V} (hs : s ∈ X) (hn : s.Nonempty) :
    (faceImage e s).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  have h := he.trans (faceImage_empty e hX hY).symm
  have h' : e ⟨s,hs⟩ = e ⟨∅,hX.1⟩ := Subtype.ext (by simpa [faceImage, hs, hX.1] using h)
  exact hn.ne_empty (congrArg Subtype.val (e.injective h'))

private def faceIsoCarrier (e : {s // s ∈ X} ≃o {s // s ∈ Y}) (hX : IsComplex X)
    (hY : IsComplex Y) : ConeCarrier X Y where
  fibre s := {t | t ⊆ faceImage e s}
  target s hs := fun t ht => hY.2 _ (e ⟨s,hs⟩).property _ (by simpa [faceImage, hs] using ht)
  nested s hs t h := by
    have ht := hX.2 s hs t h
    have he : e ⟨t,ht⟩ ≤ e ⟨s,hs⟩ := e.monotone h
    simpa [faceImage,hs,ht] using (fun u (hu : u ⊆ (e ⟨t,ht⟩).val) => hu.trans he)
  empty := Finset.empty_subset _
  apex _ hs hn := (faceImage_nonempty e hX hY hs hn).choose
  insert_mem _ hs hn _ ht := Finset.insert_subset (faceImage_nonempty e hX hY hs hn).choose_spec ht

private theorem image_roundtrip (e : {s // s ∈ X} ≃o {s // s ∈ Y})
    {s : Finset V} (hs : s ∈ X) {t : Finset W} (ht : t ∈ Y) (hst : t ⊆ faceImage e s) :
    faceImage e.symm t ⊆ s := by
  have h : (⟨t,ht⟩ : {x // x ∈ Y}) ≤ e ⟨s,hs⟩ := by
    change t ⊆ (e ⟨s,hs⟩).val
    simpa only [faceImage, dif_pos hs] using hst
  have h' := e.symm.monotone h
  rw [e.symm_apply_apply] at h'
  rw [faceImage, dif_pos ht]
  exact h'

theorem faceIso_homology (e : {s // s ∈ X} ≃o {s // s ∈ Y}) (hX : IsComplex X)
    (hY : IsComplex Y) (i : ℤ) : Nonempty (homology X i ≃ₗ[ℤ] homology Y i) := by
  let C := faceIsoCarrier e hX hY
  let D := faceIsoCarrier e.symm hY hX
  let F := carrierMap C hX
  let G := carrierMap D hY
  refine ⟨LinearEquiv.ofLinearMap (F.onHom hX i) (G.onHom hY i) ?_ ?_⟩
  · apply LinearMap.ext
    intro y
    change F.onHom hX i (G.onHom hY i y) = y
    rw [← onHom_comp G F hY hX]
    apply Eq.trans _ (onHom_ident hY i y)
    apply same_carrier_onHom (simplexCarrier hY)
    · exact carried_trans (carrierMap_carried D hY) (carrierMap_carried C hX)
        (fun s hs t ht _ hu => hu.trans (image_roundtrip e.symm hs (D.target s hs ht) ht))
    · exact fun s _ => cell_mem ⟨Finset.Subset.rfl, by simp⟩
  · apply LinearMap.ext
    intro x
    change G.onHom hY i (F.onHom hX i x) = x
    rw [← onHom_comp F G hX hY]
    apply Eq.trans _ (onHom_ident hX i x)
    apply same_carrier_onHom (simplexCarrier hX)
    · exact carried_trans (carrierMap_carried C hX) (carrierMap_carried D hY)
        (fun s hs t ht _ hu => hu.trans (image_roundtrip e hs (C.target s hs ht) ht))
    · exact fun s _ => cell_mem ⟨Finset.Subset.rfl, by simp⟩

theorem fixed_subdivision_homology (g : SimplicialInvolution X) {K : Finset (Finset W)}
    [LinearOrder (Finset V)] (hK : PresentsFixedComplex g K) (i : ℤ) :
    Nonempty (homology K i ≃ₗ[ℤ] homology (fixedSubdivision g) i) := by
  let : LinearOrder (Finset W) := LinearOrder.lift' (fun s => embeddingToCardinal s) embeddingToCardinal.injective
  obtain ⟨e⟩ := fixed_flags_iso g hK
  obtain ⟨f⟩ := faceIso_homology e (subdivision_isComplex K) (fixedSubdivision_isComplex g) i
  exact ⟨(subdivisionEquiv K hK.1 i).trans f⟩

end
end Carrier

namespace PairSequence

noncomputable section
-- The proofs of this section need the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] Submodule.module Submodule.Quotient.module
variable {A T Q : InvolutiveChains}

private abbrev H (C : InvolutiveChains) (i : ℕ) := C.kerD i ⧸ C.bdInKer i
private abbrev cl (C : InvolutiveChains) (i : ℕ) := (C.bdInKer i).mkQ

private theorem cl_zero (C : InvolutiveChains) (i : ℕ) (z : C.kerD i) :
    cl C i z = 0 ↔ ∃ w, C.d (i+1) w = z.val := Submodule.Quotient.mk_eq_zero _

structure Map (C D : InvolutiveChains) where
  f : ∀ i, C.group i →ₗ[ℤ] D.group i
  comm : ∀ i x, D.d i (f (i+1) x) = f i (C.d i x)
  equiv : ∀ i x, f i ((C.act i).act x) = (D.act i).act (f i x)

private def Map.cycles {C D : InvolutiveChains} (F : Map C D) (i : ℕ) :
    C.kerD i →ₗ[ℤ] D.kerD i := ((F.f (i+1)).comp (C.kerD i).subtype).codRestrict _ (by
  intro x
  change D.d i (F.f (i+1) x.val) = 0
  rw [F.comm, show C.d i x.val = 0 from x.property, map_zero])

private def Map.hom {C D : InvolutiveChains} (F : Map C D) (i : ℕ) : H C i →ₗ[ℤ] H D i :=
  (C.bdInKer i).mapQ _ (F.cycles i) (by
    rintro x ⟨w, hw⟩
    exact ⟨F.f (i+2) w, by rw [F.comm, hw]; rfl⟩)

private theorem Map.hom_equiv {C D : InvolutiveChains} (F : Map C D) (i) (x : H C i) :
    F.hom i ((C.homAct i).act x) = (D.homAct i).act (F.hom i x) := by
  obtain ⟨z, rfl⟩ := (C.bdInKer i).mkQ_surjective x
  apply congrArg (cl D i)
  exact Subtype.ext (F.equiv (i+1) z.val)

/-- A short exact sequence of complexes with an equivariant linear section in each degree. -/
structure Split (A T Q : InvolutiveChains) where
  row : ∀ i, TateSES (A.act i) (T.act i) (Q.act i)
  incl_comm : ∀ i x, T.d i ((row (i+1)).incl x) = (row i).incl (A.d i x)
  proj_comm : ∀ i x, Q.d i ((row (i+1)).proj x) = (row i).proj (T.d i x)
  lift : ∀ i, Q.group i →ₗ[ℤ] T.group i
  proj_lift : ∀ i x, (row i).proj (lift i x) = x
  lift_equiv : ∀ i x, lift i ((Q.act i).act x) = (T.act i).act (lift i x)

variable (S : Split A T Q)
namespace Split

private def inc : Map A T := ⟨fun i => (S.row i).incl, S.incl_comm, fun i => (S.row i).incl_act⟩
private def proj : Map T Q := ⟨fun i => (S.row i).proj, S.proj_comm, fun i => (S.row i).proj_act⟩

private theorem lift_cycle (i : ℕ) (x : Q.kerD (i+1)) :
    ∃ y, (S.row (i+1)).incl y = T.d (i+1) (S.lift (i+2) x.val) :=
  ((S.row _).exactAt _).mp (by
    rw [← S.proj_comm, S.proj_lift]
    exact x.property)

private def deltaValue (i : ℕ) : Q.kerD (i+1) →ₗ[ℤ] A.group (i+1) :=
  let f := (T.d (i+1)).comp ((S.lift (i+2)).comp (Q.kerD (i+1)).subtype)
  let e := LinearEquiv.ofInjective (S.row (i+1)).incl (S.row (i+1)).injective
  e.symm.toLinearMap.comp (f.codRestrict (LinearMap.range (S.row (i+1)).incl) (S.lift_cycle i))

private theorem deltaValue_spec (i : ℕ) (x : Q.kerD (i+1)) :
    (S.row (i+1)).incl (S.deltaValue i x) = T.d (i+1) (S.lift (i+2) x.val) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (S.row (i+1)).incl (S.row (i+1)).injective).apply_symm_apply
    ⟨_, S.lift_cycle i x⟩)

private def deltaCycles (i : ℕ) : Q.kerD (i+1) →ₗ[ℤ] A.kerD i :=
  (S.deltaValue i).codRestrict (A.kerD i) (fun x => (S.row i).injective (by
    rw [← S.incl_comm, S.deltaValue_spec, T.d_squared, map_zero]))

private theorem delta_spec (i) (x : Q.kerD (i+1)) :
    (S.row (i+1)).incl (S.deltaCycles i x).val = T.d (i+1) (S.lift (i+2) x.val) :=
  S.deltaValue_spec i x

private def delta (i : ℕ) : H Q (i+1) →ₗ[ℤ] H A i :=
  (Q.bdInKer (i+1)).mapQ _ (S.deltaCycles i) (by
    rintro x ⟨v,hv⟩
    change Q.d (i+2) v = x.val at hv
    obtain ⟨u,hu⟩ := ((S.row (i+2)).exactAt (S.lift _ x.val - T.d _ (S.lift _ v))).mp (by
      rw [map_sub, S.proj_lift, ← S.proj_comm, S.proj_lift, hv, sub_self])
    refine ⟨u,(S.row (i+1)).injective ?_⟩
    change (S.row (i+1)).incl (A.d (i+1) u) = (S.row (i+1)).incl (S.deltaCycles i x).val
    rw [← S.incl_comm, hu, map_sub, T.d_squared, sub_zero, S.delta_spec])

private theorem delta_equiv (i) (x : H Q (i+1)) :
    S.delta i ((Q.homAct (i+1)).act x) = (A.homAct i).act (S.delta i x) := by
  obtain ⟨z,rfl⟩ := (Q.bdInKer _).mkQ_surjective x
  apply congrArg (cl A i)
  apply Subtype.ext
  apply (S.row (i+1)).injective
  change (S.row _).incl (S.deltaCycles i ((Q.kerAct _).act z)).val =
    (S.row _).incl ((A.act _).act (S.deltaCycles i z).val)
  rw [S.delta_spec, (S.row _).incl_act, S.delta_spec]
  change T.d _ (S.lift _ ((Q.act _).act z.val)) = _
  rw [S.lift_equiv, T.d_act]

private theorem exact_total (i : ℕ) (x : H T i) :
    (S.proj.hom i) x = 0 ↔ ∃ y, S.inc.hom i y = x := by
  obtain ⟨z,rfl⟩ := (T.bdInKer _).mkQ_surjective x
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (cl_zero Q i (S.proj.cycles i z)).mp h
    change Q.d (i+1) w = (S.row _).proj z.val at hw
    obtain ⟨a,ha⟩ := ((S.row _).exactAt (z.val - T.d _ (S.lift _ w))).mp (by
      rw [map_sub, ← S.proj_comm, S.proj_lift, hw, sub_self])
    have hza : A.d i a = 0 := (S.row _).injective (by
      rw [← S.incl_comm, ha, map_sub, T.d_squared, sub_zero, map_zero]; exact z.property)
    let u : A.kerD i := ⟨a,hza⟩
    refine ⟨cl A i u, ?_⟩
    apply sub_eq_zero.mp
    change cl T i (S.inc.cycles i u) - cl T i z = 0
    rw [← map_sub]
    apply (cl_zero ..).mpr
    refine ⟨-S.lift _ w, ?_⟩
    change T.d _ _ = (S.row _).incl a - z.val
    rw [map_neg, ha]; abel
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := (A.bdInKer i).mkQ_surjective y
    rw [← hy]
    change cl Q i (S.proj.cycles i (S.inc.cycles i a)) = 0
    apply (cl_zero ..).mpr
    exact ⟨0,(map_zero _).trans ((S.row _).proj_incl a.val).symm⟩

private theorem exact_rel (i : ℕ) (x : H Q (i+1)) :
    S.delta i x = 0 ↔ ∃ y, S.proj.hom (i+1) y = x := by
  obtain ⟨r,rfl⟩ := (Q.bdInKer _).mkQ_surjective x
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (cl_zero A i (S.deltaCycles i r)).mp h
    let z := S.lift _ r.val - (S.row _).incl a
    have hz : T.d (i+1) z = 0 := by
      rw [show z = _ - _ from rfl, map_sub, S.incl_comm, ha, S.delta_spec, sub_self]
    refine ⟨cl T _ ⟨z,hz⟩, congrArg (cl Q _) (Subtype.ext ?_)⟩
    change (S.row _).proj z = r.val
    simp [z, S.proj_lift, TateSES.proj_incl]
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (T.bdInKer _).mkQ_surjective y
    rw [← hy]
    apply (cl_zero A i (S.deltaCycles i (S.proj.cycles _ z))).mpr
    obtain ⟨a,ha⟩ := ((S.row _).exactAt (S.lift _ ((S.row _).proj z.val) - z.val)).mp (by
      rw [map_sub, S.proj_lift, sub_self])
    refine ⟨a,(S.row _).injective ?_⟩
    rw [← S.incl_comm, ha, map_sub, show T.d (i+1) z.val = 0 from z.property, sub_zero, S.delta_spec] <;> rfl

private theorem exact_base (i : ℕ) (x : H A i) :
    S.inc.hom i x = 0 ↔ ∃ y, S.delta i y = x := by
  obtain ⟨a,rfl⟩ := (A.bdInKer _).mkQ_surjective x
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (cl_zero T i (S.inc.cycles i a)).mp h
    change T.d (i+1) z = (S.row _).incl a.val at hz
    let r : Q.kerD (i+1) := ⟨(S.row _).proj z, by
      rw [LinearMap.mem_ker, S.proj_comm, hz, (S.row _).proj_incl]⟩
    refine ⟨cl Q _ r, ?_⟩
    apply sub_eq_zero.mp
    change cl A i (S.deltaCycles i r) - cl A i a = 0
    rw [← map_sub]
    apply (cl_zero ..).mpr
    obtain ⟨b,hb⟩ := ((S.row _).exactAt (S.lift _ r.val - z)).mp (by
      rw [map_sub, S.proj_lift, show r.val = _ from rfl, sub_self])
    refine ⟨b,(S.row _).injective ?_⟩
    change (S.row _).incl (A.d _ b) = (S.row _).incl ((S.deltaCycles i r).val - a.val)
    rw [← S.incl_comm, hb, map_sub, map_sub, S.delta_spec, hz]
  · rintro ⟨y,hy⟩
    obtain ⟨r,rfl⟩ := (Q.bdInKer _).mkQ_surjective y
    rw [← hy]
    exact (cl_zero T i (S.inc.cycles i (S.deltaCycles i r))).mpr
      ⟨S.lift _ r.val,(S.delta_spec i r).symm⟩

end Split

private theorem inj_exact {L M N : Type*} [AddCommGroup L] [Module ℤ L]
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : L →ₗ[ℤ] M) (g : M →ₗ[ℤ] N) (h : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hz : Subsingleton L) : Function.Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (h x).mp hx
  rw [hz.elim y 0, map_zero]

private theorem surj_exact {L M N : Type*} [AddCommGroup L] [Module ℤ L]
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : L →ₗ[ℤ] M) (g : M →ₗ[ℤ] N) (h : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hz : Subsingleton N) : Function.Surjective f := fun x => (h x).mp (hz.elim _ _)

private theorem equivSymm {L M : Type*} [AddCommGroup L] [Module ℤ L] [AddCommGroup M] [Module ℤ M]
    {a : InvolutionModule L} {b : InvolutionModule M} {e : L ≃ₗ[ℤ] M}
    (he : ∀ x, e (a.act x) = b.act (e x)) (y : M) : e.symm (b.act y) = a.act (e.symm y) := by
  apply e.injective
  simp [he]

private theorem eqv_trans {L M N : Type*} [AddCommGroup L] [Module ℤ L]
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    {a : InvolutionModule L} {b : InvolutionModule M} {c : InvolutionModule N}
    (hab : EquivariantlyIsomorphic a b) (hbc : EquivariantlyIsomorphic b c) :
    EquivariantlyIsomorphic a c := by
  obtain ⟨e,he⟩ := hab
  obtain ⟨f,hf⟩ := hbc
  exact ⟨e.trans f, fun x => by simp [he,hf]⟩

private def transportSES {L M N L' M' N' : Type*} [AddCommGroup L] [Module ℤ L]
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    [AddCommGroup L'] [Module ℤ L'] [AddCommGroup M'] [Module ℤ M'] [AddCommGroup N'] [Module ℤ N']
    {a : InvolutionModule L} {b : InvolutionModule M} {c : InvolutionModule N}
    {a' : InvolutionModule L'} {b' : InvolutionModule M'} {c' : InvolutionModule N'}
    (s : TateSES a b c) (ha : EquivariantlyIsomorphic a a') (hb : EquivariantlyIsomorphic b b')
    (hc : EquivariantlyIsomorphic c c') : TateSES a' b' c' := by
  let e := ha.choose
  let f := hb.choose
  let k := hc.choose
  have he : ∀ x, e (a.act x) = a'.act (e x) := ha.choose_spec
  have hf : ∀ x, f (b.act x) = b'.act (f x) := hb.choose_spec
  have hk : ∀ x, k (c.act x) = c'.act (k x) := hc.choose_spec
  exact {
    incl := f.toLinearMap.comp (s.incl.comp e.symm.toLinearMap)
    proj := k.toLinearMap.comp (s.proj.comp f.symm.toLinearMap)
    incl_act := fun x => by change f (s.incl (e.symm (a'.act x))) = _; rw [equivSymm he, s.incl_act, hf]; rfl
    proj_act := fun x => by change k (s.proj (f.symm (b'.act x))) = _; rw [equivSymm hf, s.proj_act, hk]; rfl
    injective := f.injective.comp (s.injective.comp e.symm.injective)
    surjective := k.surjective.comp (s.surjective.comp f.symm.surjective)
    exactAt := fun x => by
      change k (s.proj (f.symm x)) = 0 ↔ ∃ y, f (s.incl (e.symm y)) = x
      rw [k.map_eq_zero_iff, s.exactAt]
      constructor
      · rintro ⟨v,hv⟩
        exact ⟨e v, by simp [hv]⟩
      · rintro ⟨v,hv⟩
        exact ⟨e.symm v, by rw [← hv, f.symm_apply_apply]⟩ }

include S in
theorem relativeData (m d : ℕ) {L M : Type} [AddCommGroup L] [Module ℤ L] [AddCommGroup M] [Module ℤ M]
    (top : InvolutionModule L) (fixed : InvolutionModule M)
    (ht : EquivariantlyIsomorphic (T.homAct m) top) (ha : EquivariantlyIsomorphic (A.homAct d) fixed)
    (hT : ∀ i, i ≠ m → Subsingleton (H T i)) (hA : ∀ i, i ≠ d → Subsingleton (H A i))
    (hzero : Subsingleton (T.group 0)) (habove : Subsingleton (H Q (m+1))) :
    Nonempty (RelativeHomologyData Q.chainData m d top fixed) := by
  have hp (i) (hi : i ≠ d+1) : Function.Surjective (S.proj.hom i) := by
    cases i with
    | zero =>
      intro x
      obtain ⟨r,rfl⟩ := (Q.bdInKer _).mkQ_surjective x
      let z : T.kerD 0 := ⟨S.lift 1 r.val, hzero.elim _ _⟩
      exact ⟨cl T 0 z, congrArg (cl Q 0) (Subtype.ext (S.proj_lift 1 r.val))⟩
    | succ j =>
      exact surj_exact _ _ (S.exact_rel j) (hA j (by omega))
  have hpi (i) (hi : i ≠ d) := inj_exact _ _ (S.exact_total i) (hA i hi)
  have hδi (i) (hi : i+1 ≠ m) := inj_exact _ _ (S.exact_rel i) (hT (i+1) hi)
  have hδs (i) (hi : i ≠ m) := surj_exact _ _ (S.exact_base i) (hT i hi)
  have reflQ : EquivariantlyIsomorphic (Q.homAct m) (Q.homAct m) :=
    ⟨LinearEquiv.refl ℤ _,fun _ => rfl⟩
  refine ⟨⟨?_,?_,?_,?_⟩⟩
  · intro i him hid
    let : Subsingleton (H T i) := hT i him
    exact (hp i hid).subsingleton
  · intro hsep
    let e := LinearEquiv.ofBijective (S.proj.hom m) ⟨hpi m (by omega),hp m (by omega)⟩
    let f := LinearEquiv.ofBijective (S.delta d) ⟨hδi d (by omega),hδs d (by omega)⟩
    exact ⟨eqv_trans ⟨e.symm,equivSymm (e := e) (S.proj.hom_equiv m)⟩ ht,
      eqv_trans ⟨f,S.delta_equiv d⟩ ha⟩
  · intro hmd
    subst m
    let s : TateSES (T.homAct (d+1)) (Q.homAct (d+1)) (A.homAct d) :=
      ⟨S.proj.hom _, S.delta d, S.proj.hom_equiv _, S.delta_equiv _,
        hpi _ (by omega), hδs _ (by omega), S.exact_rel d⟩
    exact transportSES s ht reflQ ha
  · intro hmd
    subst m
    let s : TateSES (A.homAct d) (T.homAct d) (Q.homAct d) :=
      ⟨S.inc.hom _, S.proj.hom _, S.inc.hom_equiv _, S.proj.hom_equiv _,
        inj_exact _ _ (S.exact_base d) habove, hp _ (by omega), S.exact_total d⟩
    exact transportSES s ha ht reflQ

end
end PairSequence

namespace SubdivisionPair

noncomputable section
-- The proofs of this section need the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] Submodule.module Submodule.Quotient.module
variable {V W : Type} [LinearOrder V] [LinearOrder W]
variable {X : Finset (Finset V)}

private def identityAction (X : Finset (Finset V)) : SimplicialInvolution X where
  perm := Equiv.refl _
  twice _ := rfl
  preserves s hs := by simpa using hs

private theorem identity_chain (X : Finset (Finset V)) (i : ℤ) (c : Chains X i) :
    chainAction (identityAction X) i c = c := by
  funext s
  have ho := orientation_of_pointwise_fixed (identityAction X) s.val (by intro _ _; rfl)
  have hp : facePerm (identityAction X) i s = s := Subtype.ext (by simp [facePerm, identityAction])
  change orientation _ s.val * c (facePerm _ i s) = c s
  rw [ho, hp, one_mul]

private theorem identity_hom (X : Finset (Finset V)) (i : ℤ) (x : homology X i) :
    (homologyAction (identityAction X) i).act x = x := by
  obtain ⟨z,rfl⟩ := (boundariesInCycles X i).mkQ_surjective x
  apply congrArg (boundariesInCycles X i).mkQ
  exact Subtype.ext (identity_chain _ _ _)

private def absolute (g : SimplicialInvolution X) (hX : IsComplex X) : InvolutiveChains where
  group n := ModuleCat.of ℤ (Chains X ((n:ℤ)-2))
  act n := ⟨chainAction g _, LLLATL.chainAction_twice g _⟩
  d n := bd X _ _
  d_squared _ x := bd_squared hX (by push_cast; omega) x
  d_act _ x := chainAction_boundary g _ _ x

private def atDegrees (g : SimplicialInvolution X) (k j l : ℤ) :
    InvolutionModule ((LinearMap.ker (bd X j l)) ⧸
      (LinearMap.range (bd X k j)).comap (LinearMap.ker (bd X j l)).subtype) := by
  let a : InvolutionModule (Chains X j) := ⟨chainAction g j, LLLATL.chainAction_twice g j⟩
  let b := restrictAction (t := a) (LinearMap.ker (bd X j l)) (by
    intro x hx
    change bd X j l (chainAction g j x) = 0
    rw [chainAction_boundary, show bd X j l x = 0 from hx, map_zero])
  exact quotientAction (t := b) ((LinearMap.range (bd X k j)).comap (LinearMap.ker (bd X j l)).subtype) (by
    rintro z ⟨x, hx⟩
    exact ⟨chainAction g k x, by rw [chainAction_boundary, hx]; rfl⟩)

private theorem absolute_homology (g : SimplicialInvolution X) (hX : IsComplex X) (n : ℕ)
    (j : ℤ) (hj : (n:ℤ)-1 = j) :
    EquivariantlyIsomorphic ((absolute g hX).homAct n) (homologyAction g j) := by
  have align (k u l : ℤ) (hk : k = j+1) (hu : u = j) (hl : l = j-1) :
      EquivariantlyIsomorphic (atDegrees g k u l) (homologyAction g j) := by
    subst k u l
    exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩
  exact align ((↑(n+1+1) : ℤ)-2) ((↑(n+1) : ℤ)-2) ((n:ℤ)-2)
    (by push_cast; omega) (by push_cast; omega) (by omega)

private def inclusion {A Y : Finset (Finset V)} (hAY : A ⊆ Y) : Carrier.ChainMap A Y where
  lin := LinearMap.id
  grade _ hs := Carrier.cell_mem ⟨hAY hs,rfl⟩
  comm _ _ := rfl
  aug := rfl

private theorem incl_at {A Y : Finset (Finset V)} (hAY : A ⊆ Y) (i : ℤ)
    (z : Chains A i) (s : faces Y i) (hs : s.val ∈ A) :
    (inclusion hAY).onChains i z s =
      z ⟨s.val, Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp s.property).2⟩⟩ :=
  congrFun (Carrier.read_encode z) ⟨s.val, Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp s.property).2⟩⟩

private theorem incl_off {A Y : Finset (Finset V)} (hAY : A ⊆ Y) (i : ℤ)
    (z : Chains A i) (s : faces Y i) (hs : s.val ∉ A) :
    (inclusion hAY).onChains i z s = 0 :=
  (Finsupp.mem_supported' ℤ _).mp (Carrier.encode_mem z) _ (fun h => hs (Finset.mem_filter.mp h).1)

private theorem fixed_subset (g : SimplicialInvolution X) : fixedSubdivision g ⊆ subdivision X :=
  fun f hf => ((mem_fixedSubdivision g f).mp hf).1

private theorem fixed_iff (g : SimplicialInvolution X) [LinearOrder (Finset V)]
    (i : ℤ) (s : faces (subdivision X) i) :
    s.val ∈ fixedSubdivision g ↔ facePerm (subdivisionAction g) i s = s := by
  classical
  rw [fixedSubdivision, Finset.mem_filter, and_iff_right (Finset.mem_filter.mp s.property).1]
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

private theorem moving_fixed_at (g : SimplicialInvolution X) (i : ℤ) (z : Chains X i)
    (s : faces X i) (hs : facePerm g i s = s) : (movingProj g i z).val s = 0 := by
  classical
  simp [movingProj,hs]

private theorem moving_nonfixed_at (g : SimplicialInvolution X) (i : ℤ) (z : Chains X i)
    (s : faces X i) (hs : facePerm g i s ≠ s) : (movingProj g i z).val s = z s := by
  classical
  simp [movingProj,hs]

private def row (g : SimplicialInvolution X) [LinearOrder (Finset V)] (i : ℤ) :
    TateSES (⟨chainAction (identityAction (fixedSubdivision g)) i, LLLATL.chainAction_twice _ _⟩)
      (⟨chainAction (subdivisionAction g) i, LLLATL.chainAction_twice _ _⟩)
      (movingAction (subdivisionAction g) i) := by
  classical
  let A := fixedSubdivision g
  let Y := subdivision X
  let hAY := fixed_subset g
  let G := subdivisionAction g
  let f := facePerm G i
  let I := (inclusion hAY).onChains i
  let restrict (z : Chains Y i) : Chains A i := fun a =>
    z ⟨a.val, Finset.mem_filter.mpr ⟨hAY (Finset.mem_filter.mp a.property).1,
      (Finset.mem_filter.mp a.property).2⟩⟩
  have hres (z : Chains A i) : restrict (I z) = z := by
    funext a
    exact incl_at hAY i z _ (Finset.mem_filter.mp a.property).1
  refine {
    incl := I
    proj := movingProj G i
    incl_act := ?_
    proj_act := movingProj_act G i
    injective := Function.LeftInverse.injective hres
    surjective := ?_
    exactAt := ?_ }
  · intro z
    change I (chainAction (identityAction A) i z) = chainAction G i (I z)
    rw [identity_chain]
    funext s
    change I z s = orientation G s.val * I z (f s)
    by_cases hs : f s = s
    · rw [hs, stable_flag_orientation g (Finset.mem_filter.mp s.property).1 (congrArg Subtype.val hs), one_mul]
    · have hns := (fixed_iff g i s).not.mpr hs
      have hnt := (fixed_iff g i (f s)).not.mpr (fun h => hs (f.injective h))
      rw [show I z s = 0 from incl_off hAY i z s hns,
        show I z (f s) = 0 from incl_off hAY i z _ hnt, mul_zero]
  · intro z
    refine ⟨z.val,Subtype.ext ?_⟩
    funext s
    by_cases hs : f s = s
    · exact (moving_fixed_at G i z.val s hs).trans (z.property s hs).symm
    · exact moving_nonfixed_at G i z.val s hs
  · intro z
    constructor
    · intro hz
      refine ⟨restrict z, ?_⟩
      funext s
      by_cases hs : s.val ∈ A
      · exact incl_at hAY i (restrict z) s hs
      · rw [show I (restrict z) s = 0 from incl_off hAY i _ _ hs]
        have h := congrFun (congrArg Subtype.val hz) s
        exact h.symm.trans (moving_nonfixed_at G i z s ((fixed_iff g i s).not.mp hs))
    · rintro ⟨a,rfl⟩
      apply Subtype.ext
      funext s
      by_cases hs : f s = s
      · exact moving_fixed_at G i (I a) s hs
      · exact (moving_nonfixed_at G i (I a) s hs).trans (incl_off hAY i a s ((fixed_iff g i s).not.mpr hs))

private def sequence (g : SimplicialInvolution X) [LinearOrder (Finset V)] :
    PairSequence.Split (absolute (identityAction (fixedSubdivision g)) (fixedSubdivision_isComplex g))
      (absolute (subdivisionAction g) (subdivision_isComplex X)) (relativeChains g) where
  row n := row g ((n:ℤ)-2)
  incl_comm n x := ((inclusion (fixed_subset g)).onChains_boundary (fixedSubdivision_isComplex g)
    _ _ (by push_cast; omega) x).symm
  proj_comm n x := movingProj_bd _ (fun _ hf hs => (stable_flag_iff_pointwise g hf).mp hs) _ _ x
  lift n := (movingChains (subdivisionAction g) _).subtype
  proj_lift n x := by
    apply Subtype.ext
    funext s
    by_cases hs : facePerm (subdivisionAction g) _ s = s
    · exact (moving_fixed_at _ _ x.val s hs).trans (x.property s hs).symm
    · exact moving_nonfixed_at _ _ x.val s hs
  lift_equiv _ _ := rfl

private theorem exact_data (g : SimplicialInvolution X) {K : Finset (Finset W)}
    [LinearOrder (Finset V)] (hX : IsComplex X) (hK : PresentsFixedComplex g K)
    (m d : ℤ) (hm : dim X = m) (hd : -1 ≤ d) (hdm : d ≤ m)
    (hHX : ∀ i, i ≠ m → Subsingleton (homology X i))
    (hHK : ∀ i, i ≠ d → Subsingleton (homology K i)) :
    Nonempty (RelativeHomologyData (relativeChains g).chainData (m+1).toNat (d+1).toNat
      (homologyAction g m) (trivialAction (homology K d))) := by
  let A := absolute (identityAction (fixedSubdivision g)) (fixedSubdivision_isComplex g)
  let T := absolute (subdivisionAction g) (subdivision_isComplex X)
  have absT (n : ℕ) (j : ℤ) (hj : (n:ℤ)-1 = j) :
      EquivariantlyIsomorphic (T.homAct n) (homologyAction g j) := by
    obtain ⟨e,he⟩ := Carrier.subdivision_equivariant g hX j
    exact PairSequence.eqv_trans (absolute_homology _ _ n j hj)
      ⟨e.symm, PairSequence.equivSymm he⟩
  have absA (n : ℕ) (j : ℤ) (hj : (n:ℤ)-1 = j) :
      EquivariantlyIsomorphic (A.homAct n) (trivialAction (homology K j)) := by
    obtain ⟨e⟩ := Carrier.fixed_subdivision_homology g hK j
    apply PairSequence.eqv_trans (absolute_homology _ _ n j hj)
    exact ⟨e.symm,fun x => by rw [identity_hom]; rfl⟩
  apply PairSequence.relativeData (sequence g) _ _ _ _
    (absT _ m (by omega)) (absA _ d (by omega))
  · intro n hn
    obtain ⟨e,_⟩ := absT n _ rfl
    let : Subsingleton (homology X ((n:ℤ)-1)) := hHX _ (by omega)
    exact e.injective.subsingleton
  · intro n hn
    obtain ⟨e,_⟩ := absA n _ rfl
    let : Subsingleton (homology K ((n:ℤ)-1)) := hHK _ (by omega)
    exact e.injective.subsingleton
  · constructor
    intro a b
    funext s
    have h := (Finset.mem_filter.mp s.property).2
    omega
  · let n := (m+1).toNat+1
    have hzero (z : (relativeChains g).kerD n) : z = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext s
      obtain ⟨hs,hc⟩ := Finset.mem_filter.mp s.property
      have := subdivision_card_bound hs
      change ((X.sup Finset.card : ℕ) : ℤ)-1 = m at hm
      change (s.val.card : ℤ) = (↑(n+1):ℤ)-2+1 at hc
      dsimp [n] at hc
      omega
    constructor
    intro a b
    obtain ⟨u,rfl⟩ := ((relativeChains g).bdInKer n).mkQ_surjective a
    obtain ⟨v,rfl⟩ := ((relativeChains g).bdInKer n).mkQ_surjective b
    rw [hzero u, hzero v]

end
end SubdivisionPair

end Lattice

theorem latticeOfDR : LLLATL.INPUT_LATL_DR.{0} → LLLATL.STMT_LATL.{0, 0} := by
  intro dr V W _ _ X g K m d N hX hm hK hd hdm hHX hHK hKd
  classical
  let : LinearOrder (Finset V) := LinearOrder.lift' (fun s => embeddingToCardinal s)
    embeddingToCardinal.injective
  let Q := (Lattice.relativeChains g).chainData
  let M := (m+1).toNat
  let D := (d+1).toNat
  let top := LLLATL.homologyAction g m
  let fixed := Lattice.trivialAction (F1.homology K d)
  suffices hrelative : Nonempty (Lattice.RelativeHomologyData Q M D top fixed) by
    obtain ⟨data⟩ := hrelative
    obtain ⟨a, b, c, h⟩ := Lattice.dr_top dr X g hm
    apply Lattice.decompose_of_tate h
    intro p
    have hle : D ≤ M := by dsimp [D,M]; omega
    have hdeg : ((M-D : ℕ) : ℤ) = m-d := by dsimp [D,M]; omega
    have hpar : Even (M-D) ↔ Even (m-d) := by rw [← hdeg, Int.even_natCast]
    have hcomp := Lattice.relative_tate_card Q M D hle
      (Lattice.relative_terms_acyclic g) (Lattice.relative_bottom g)
      (Lattice.relative_top g m hm (by omega)) data p
    simp only [hpar] at hcomp
    refine hcomp.trans ((Lattice.trivial_tate_card hKd _).trans ?_)
    cases p <;> by_cases he : Even (m-d) <;> simp [he]
  exact Lattice.SubdivisionPair.exact_data g hX hK m d hm hd hdm hHX hHK

end HXLATFUAux

theorem LULATFU.unitProof_LATFU : LULATFU.UNIT_LATFU := by
  exact HXLATFUAux.latticeOfDR HXLATFUAux.integralInvolutionClassification
