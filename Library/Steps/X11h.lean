/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Library: FilteredPermutationLattices.signRepresentation
open scoped BigOperators TensorProduct MonoidAlgebra
open Module

universe u v w

namespace FilteredPermutationLattices

/-- The rank-one integral representation associated to the sign character. -/
def signRepresentation {G : Type*} [Group G] (ε : G →* ℤˣ) : Representation ℤ G ℤ where
  toFun g := (ε g : ℤ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [Module.End.mul_apply, mul_assoc]

/-- `ℤ[X]` denotes the free integral module on the set `X`.
`Nonempty` states existence of an equivalence of the restricted representations. -/
def PrintedStatement : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (ε : G →* ℤˣ)
    (E : Type v) [AddCommGroup E] (ρ : Representation ℤ G E)
    (N : ℕ) (F : Fin (N + 1) → Subrepresentation ρ),
    Monotone F → F 0 = ⊥ → F (Fin.last N) = ⊤ →
    ∀ (X : Fin N → Type w) [∀ k, Finite (X k)] [∀ k, MulAction G (X k)]
      (π : ∀ k : Fin N, (F k.succ).toSubmodule →ₗ[ℤ] ℤ[X k]),
      (∀ k, Function.Surjective (π k)) →
      (∀ k (e : (F k.succ).toSubmodule), π k e = 0 ↔ (e : E) ∈ (F k.castSucc).toSubmodule) →
      (∀ k (g : G) (e : (F k.succ).toSubmodule),
        π k ((F k.succ).toRepresentation g e) =
          (ε g : ℤ) • Representation.ofMulAction ℤ G (X k) g (π k e)) →
      (∀ H : Subgroup G, Nonempty
        (Representation.Equiv ((ρ.tprod (signRepresentation ε)).comp H.subtype)
          ((Representation.ofMulAction ℤ G (Σ k, X k)).comp H.subtype))) ∧
      (∀ g : G, LinearMap.trace ℚ (ℚ ⊗[ℤ] E) ((ρ g).baseChange ℚ) =
        ((ε g : ℤ) : ℚ) * (Nat.card {x : Σ k, X k // g • x = x} : ℚ))

private def twist {G E : Type*} [Group G] [AddCommGroup E] (ε : G →* ℤˣ)
    (ρ : Representation ℤ G E) : Representation ℤ G E where
  toFun g := (ε g : ℤ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [Module.End.mul_apply, smul_smul]

@[simp] private theorem twist_apply {G E : Type*} [Group G] [AddCommGroup E]
    (ε : G →* ℤˣ) (ρ : Representation ℤ G E) (g : G) (x : E) :
    twist ε ρ g x = (ε g : ℤ) • ρ g x := rfl

private theorem sign_mul_self {G : Type*} [Group G] (ε : G →* ℤˣ) (g : G) :
    (ε g : ℤ) * (ε g : ℤ) = 1 := Int.isUnit_mul_self (ε g).isUnit

/-- A permuted integral basis identifies the representation with the free module on its indices. -/
private noncomputable def basisEquiv {G X A : Type*} [Group G] [MulAction G X] [AddCommGroup A]
    (σ : Representation ℤ G A) (b : Basis X ℤ A) (hb : ∀ g x, σ g (b x) = b (g • x)) :
    (Representation.ofMulAction ℤ G X).Equiv σ := by
  let d := MonoidAlgebra.basis X ℤ
  let e := d.repr.trans b.repr.symm
  have he (x : X) : e (d x) = b x := by
    apply b.repr.injective
    simp [e]
  refine Representation.Equiv.mk e (fun g => d.ext fun x => ?_)
  change e (Representation.ofMulAction ℤ G X g (d x)) = σ g (e (d x))
  rw [show Representation.ofMulAction ℤ G X g (d x) = d (g • x) by simp [d], he, he, hb]

/-- In an integral extension with permutation kernel and quotient, lift the quotient basis
equivariantly by taking coordinatewise maxima of the translates of any lifts. -/
private theorem equivariantLifts {G X Y A : Type*} [Group G] [Finite G] [Finite Y]
    [MulAction G X] [MulAction G Y] [AddCommGroup A]
    (σ : Representation ℤ G A) (i : ℤ[Y] →ₗ[ℤ] A) (q : A →ₗ[ℤ] ℤ[X])
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiG : ∀ g a, i (Representation.ofMulAction ℤ G Y g a) = σ g (i a))
    (hqG : ∀ g a, q (σ g a) = Representation.ofMulAction ℤ G X g (q a))
    (hex : ∀ a, q a = 0 ↔ ∃ p, i p = a) :
    ∃ v : X → A, (∀ x, q (v x) = MonoidAlgebra.single x 1) ∧
      ∀ g x, σ g (v x) = v (g • x) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  choose u hu using fun x : X => hq (MonoidAlgebra.single x 1)
  have existsDifference (x : X) (g : G) :
      ∃ p, i p = σ g (u (g⁻¹ • x)) - u x := by
    apply (hex _).mp
    simp [hqG, hu]
  choose d hd using existsDifference
  have cocycle (x : X) (g h : G) :
      d x (g * h) = d x g + Representation.ofMulAction ℤ G Y g (d (g⁻¹ • x) h) := by
    apply hi
    simp only [map_add, hiG, hd, map_sub, map_mul, Module.End.mul_apply, mul_inv_rev, mul_smul]
    abel
  have cocycleCoeff (x : X) (g h : G) (y : Y) :
      (d x (g * h)).coeff y = (d x g).coeff y + (d (g⁻¹ • x) h).coeff (g⁻¹ • y) := by
    simpa only [MonoidAlgebra.coeff_add, Finsupp.add_apply, Representation.coeff_ofMulAction]
      using congrArg (fun z : ℤ[Y] => z.coeff y) (cocycle x g h)
  have existsMaximum (x : X) (y : Y) : ∃ r : G, ∀ h : G, (d x h).coeff y ≤ (d x r).coeff y := by
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
      (fun g : G => (d x g).coeff y) Finset.univ_nonempty
    exact ⟨r, fun h => hr h (Finset.mem_univ h)⟩
  choose r hr using existsMaximum
  let coords := (MonoidAlgebra.coeffLinearEquiv ℤ : ℤ[Y] ≃ₗ[ℤ] Y →₀ ℤ).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ Y)
  let a (x : X) := coords.symm (fun y => (d x (r x y)).coeff y)
  have ha (x : X) (y : Y) : (a x).coeff y = (d x (r x y)).coeff y := by
    change coords (a x) y = (d x (r x y)).coeff y
    exact congrFun (coords.apply_symm_apply (fun z => (d x (r x z)).coeff z)) y
  have translate (x : X) (g : G) :
      a x = d x g + Representation.ofMulAction ℤ G Y g (a (g⁻¹ • x)) := by
    apply MonoidAlgebra.coeff_injective
    ext y
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, Representation.coeff_ofMulAction, ha]
    apply le_antisymm
    · calc
        (d x (r x y)).coeff y = (d x (g * (g⁻¹ * r x y))).coeff y := by simp
        _ = (d x g).coeff y + (d (g⁻¹ • x) (g⁻¹ * r x y)).coeff (g⁻¹ • y) :=
          cocycleCoeff x g _ y
        _ ≤ _ := Int.add_le_add le_rfl (hr (g⁻¹ • x) (g⁻¹ • y) _)
    · rw [← cocycleCoeff]
      exact hr x y _
  refine ⟨fun x => u x + i (a x), ?_, ?_⟩
  · intro x
    rw [map_add, hu, (hex _).mpr ⟨a x, rfl⟩, add_zero]
  · intro g x
    have e := congrArg i (translate (g • x) g)
    simp only [map_add, hiG, hd, inv_smul_smul] at e
    change σ g (u x + i (a x)) = u (g • x) + i (a (g • x))
    rw [map_add, e]
    abel

/-- Add a permuted basis for a quotient to a permuted basis for the kernel. -/
private theorem extendBasis {G X Y K A : Type*} [Group G] [Finite G] [Finite Y]
    [MulAction G X] [MulAction G Y] [AddCommGroup K] [AddCommGroup A]
    (τ : Representation ℤ G K) (σ : Representation ℤ G A)
    (b : Basis Y ℤ K) (hb : ∀ g y, τ g (b y) = b (g • y))
    (i : K →ₗ[ℤ] A) (q : A →ₗ[ℤ] ℤ[X])
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiG : ∀ g a, i (τ g a) = σ g (i a))
    (hqG : ∀ g a, q (σ g a) = Representation.ofMulAction ℤ G X g (q a))
    (hex : ∀ a, q a = 0 ↔ ∃ p, i p = a) :
    ∃ c : Basis (Y ⊕ X) ℤ A,
      (∀ g y, σ g (c (.inl y)) = c (.inl (g • y))) ∧
      (∀ g x, σ g (c (.inr x)) = c (.inr (g • x))) := by
  let e := basisEquiv τ b hb
  let j := i.comp e.toLinearMap
  have hjG (g : G) (p : ℤ[Y]) :
      j (Representation.ofMulAction ℤ G Y g p) = σ g (j p) := by
    exact (congrArg i (Representation.IntertwiningMap.isIntertwining _ _
      e.toIntertwiningMap g p)).trans (hiG g (e p))
  have hjEx (a : A) : q a = 0 ↔ ∃ p, j p = a := by
    constructor
    · intro ha
      obtain ⟨p, hp⟩ := (hex a).mp ha
      obtain ⟨z, rfl⟩ := e.toLinearEquiv.surjective p
      exact ⟨z, hp⟩
    · rintro ⟨p, rfl⟩
      exact (hex _).mpr ⟨e p, rfl⟩
  obtain ⟨v, hv, hvG⟩ := equivariantLifts σ j q (hi.comp e.toLinearEquiv.injective) hq hjG hqG hjEx
  let d := MonoidAlgebra.basis X ℤ
  let s := d.constr ℤ v
  have hs (x : X) : s (d x) = v x := d.constr_basis ℤ v x
  have hqs (p : ℤ[X]) : q (s p) = p := by
    have he : q.comp s = LinearMap.id := d.ext fun x => by
      change q (s (d x)) = d x
      rw [hs, hv, MonoidAlgebra.basis_apply]
    exact LinearMap.congr_fun he p
  let f := i.coprod s
  have hf (z : K × ℤ[X]) : f z = i z.1 + s z.2 := rfl
  have hqf (z : K × ℤ[X]) : q (f z) = z.2 := by
    rw [hf, map_add, (hex _).mpr ⟨z.1, rfl⟩, hqs, zero_add]
  have injective : Function.Injective f := by
    intro a z haz
    have h₂ : a.2 = z.2 := by simpa only [hqf] using congrArg q haz
    apply Prod.ext _ h₂
    apply hi
    apply add_right_cancel (b := s z.2)
    simpa only [hf, h₂] using haz
  have surjective : Function.Surjective f := by
    intro a
    obtain ⟨p, hp⟩ := (hex (a - s (q a))).mp (by rw [map_sub, hqs, sub_self])
    refine ⟨(p, q a), ?_⟩
    change i p + s (q a) = a
    rw [hp, sub_add_cancel]
  let c := (b.prod d).map (LinearEquiv.ofBijective f ⟨injective, surjective⟩)
  have hc (z : Y ⊕ X) : c z = f (b.prod d z) := rfl
  have left (y : Y) : c (.inl y) = i (b y) := by
    rw [hc]
    simp [hf, Function.comp_def]
  have right (x : X) : c (.inr x) = v x := by
    rw [hc]
    simp [hf, Function.comp_def, hs]
  refine ⟨c, fun g y => ?_, fun g x => ?_⟩
  · rw [left, left, ← hiG, hb]
  · rw [right, right, hvG]

private def stageIndex {N : ℕ} (i : Fin (N + 1)) (j : Fin i.val) : Fin N :=
  ⟨j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩

private abbrev Prefix {N : ℕ} (X : Fin N → Type*) (i : Fin (N + 1)) :=
  Σ j : Fin i.val, X (stageIndex i j)

private def prefixEquiv {N : ℕ} (X : Fin N → Type*) (k : Fin N) :
    Prefix X k.castSucc ⊕ X k ≃ Prefix X k.succ where
  toFun
    | Sum.inl ⟨j, x⟩ => ⟨j.castSucc, x⟩
    | Sum.inr x => ⟨Fin.last k.val, x⟩
  invFun z := (Fin.lastCases (motive := fun j => X (stageIndex k.succ j) → _)
    Sum.inr (fun j x => Sum.inl ⟨j, x⟩) z.1) z.2
  left_inv := by
    rintro (⟨j, x⟩ | x) <;> simp <;> rfl
  right_inv := by
    rintro ⟨j, x⟩
    revert x
    refine Fin.lastCases ?_ (fun j => ?_) j <;> intro x <;> simp

private theorem filteredBasis {G E : Type*} [Group G] [Finite G] [AddCommGroup E]
    (ε : G →* ℤˣ) (ρ : Representation ℤ G E) {N : ℕ}
    (F : Fin (N + 1) → Subrepresentation ρ) (hF : Monotone F) (h₀ : F 0 = ⊥)
    (X : Fin N → Type*) [∀ k, Finite (X k)] [∀ k, MulAction G (X k)]
    (π : ∀ k : Fin N, (F k.succ).toSubmodule →ₗ[ℤ] ℤ[X k])
    (hsurj : ∀ k, Function.Surjective (π k))
    (hker : ∀ k (e : (F k.succ).toSubmodule),
      π k e = 0 ↔ (e : E) ∈ (F k.castSucc).toSubmodule)
    (hπ : ∀ k (g : G) (e : (F k.succ).toSubmodule),
      π k ((F k.succ).toRepresentation g e) =
        (ε g : ℤ) • Representation.ofMulAction ℤ G (X k) g (π k e)) :
    ∀ k : Fin (N + 1), ∃ b : Basis (Prefix X k) ℤ (F k).toSubmodule,
      ∀ (g : G) (x : Prefix X k), twist ε (F k).toRepresentation g (b x) = b (g • x) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    have _ : IsEmpty (Prefix X (0 : Fin (N + 1))) := ⟨fun x => Fin.elim0 x.1⟩
    have _ : Subsingleton (F 0).toSubmodule := Submodule.subsingleton_iff_eq_bot.mpr
      (congrArg Subrepresentation.toSubmodule h₀)
    exact ⟨Basis.empty _, fun _ x => isEmptyElim x⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    have hle : (F k.castSucc).toSubmodule ≤ (F k.succ).toSubmodule :=
      hF (show k.castSucc ≤ k.succ from Nat.le_succ k.val)
    let i := Submodule.inclusion hle
    have hiG (g : G) (a : (F k.castSucc).toSubmodule) :
        i (twist ε (F k.castSucc).toRepresentation g a) =
          twist ε (F k.succ).toRepresentation g (i a) := Subtype.ext rfl
    have hqG (g : G) (a : (F k.succ).toSubmodule) :
        π k (twist ε (F k.succ).toRepresentation g a) =
          Representation.ofMulAction ℤ G (X k) g (π k a) := by
      rw [twist_apply, map_smul, hπ, smul_smul, sign_mul_self, one_smul]
    have hex (a : (F k.succ).toSubmodule) : π k a = 0 ↔ ∃ p, i p = a := by
      rw [hker]
      constructor
      · intro ha
        exact ⟨⟨a.val, ha⟩, Subtype.ext rfl⟩
      · rintro ⟨p, rfl⟩
        exact p.property
    obtain ⟨c, hc₁, hc₂⟩ := extendBasis _ _ b hb i (π k)
      (Submodule.inclusion_injective hle) (hsurj k) hiG hqG hex
    let e := prefixEquiv X k
    refine ⟨c.reindex e, fun g x => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Basis.reindex_apply, e.symm_apply_apply, Basis.reindex_apply]
    rcases z with (⟨j, x⟩ | x)
    · have he : g • e (.inl ⟨j, x⟩) = e (.inl ⟨j, g • x⟩) := rfl
      rw [he, e.symm_apply_apply, hc₁]
      rfl
    · have he : g • e (.inr x) = e (.inr (g • x)) := rfl
      rw [he, e.symm_apply_apply, hc₂]

private theorem traceOfSignedBasis {G E X : Type*} [Group G] [AddCommGroup E] [Finite X]
    [MulAction G X] (ε : G →* ℤˣ) (ρ : Representation ℤ G E) (b : Basis X ℤ E)
    (hb : ∀ g x, twist ε ρ g (b x) = b (g • x)) (g : G) :
    LinearMap.trace ℚ (ℚ ⊗[ℤ] E) ((ρ g).baseChange ℚ) =
      ((ε g : ℤ) : ℚ) * (Nat.card {x : X // g • x = x} : ℚ) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have signed (x : X) : ρ g (b x) = (ε g : ℤ) • b (g • x) := by
    rw [← hb g x, twist_apply, smul_smul, sign_mul_self, one_smul]
  let B := b.baseChange ℚ
  have diagonal (x : X) :
      LinearMap.toMatrix B B ((ρ g).baseChange ℚ) x x =
        if g • x = x then ((ε g : ℤ) : ℚ) else 0 := by
    simp only [LinearMap.toMatrix_apply, B, Basis.baseChange_apply, LinearMap.baseChange_tmul,
      Basis.baseChange_repr_tmul, signed, map_smul, Finsupp.smul_apply]
    by_cases he : g • x = x <;> simp [he]
  rw [LinearMap.trace_eq_matrix_trace ℚ B, Matrix.trace]
  simp only [Matrix.diag_apply, diagonal]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact mul_comm _ _

theorem filteredPermutationLattices : PrintedStatement.{u, v, w} := by
  intro G _ _ ε E _ ρ N F hF h₀ hN X _ _ π hsurj hker hπ
  obtain ⟨bN, hbN⟩ := filteredBasis ε ρ F hF h₀ X π hsurj hker hπ (Fin.last N)
  have htop : (F (Fin.last N)).toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hN
  let eTop := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  let b : Basis (Σ k, X k) ℤ E := bN.map eTop
  have hb (g : G) (x : Σ k, X k) : twist ε ρ g (b x) = b (g • x) := by
    exact congrArg (fun a : (F (Fin.last N)).toSubmodule => (a : E)) (hbN g x)
  let e := basisEquiv (twist ε ρ) b hb
  refine ⟨?_, traceOfSignedBasis ε ρ b hb⟩
  intro H
  let r := TensorProduct.rid ℤ E
  refine ⟨Representation.Equiv.mk (r.trans e.toLinearEquiv.symm) fun g => LinearMap.ext fun z => ?_⟩
  obtain ⟨a, rfl⟩ := r.symm.surjective z
  change e.toLinearEquiv.symm (r (TensorProduct.map (ρ (g : G)) (signRepresentation ε (g : G))
    (r.symm a))) = Representation.ofMulAction ℤ G (Σ k, X k) (g : G)
      (e.toLinearEquiv.symm (r (r.symm a)))
  rw [r.apply_symm_apply]
  change e.toLinearEquiv.symm (r (TensorProduct.map (ρ (g : G)) (signRepresentation ε (g : G))
    (a ⊗ₜ[ℤ] (1 : ℤ)))) = _
  rw [TensorProduct.map_tmul]
  have hsign : signRepresentation ε (g : G) (1 : ℤ) = (ε (g : G) : ℤ) := by
    change (ε (g : G) : ℤ) • (1 : ℤ) = _
    simp
  rw [hsign]
  exact Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap (g : G) a

end FilteredPermutationLattices
