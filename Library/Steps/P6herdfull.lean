/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Cryst
public import Mathlib
public import Library.Steps.P6ju
public import Library.Steps.P6s3
public import Library.Steps.P6i3
public import Library.Steps.Sup1
public import Library.Steps.P6p34d

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false

namespace FAMIN

variable {D A : Type} [CommRing D] [CommRing A]

/-- An action of the species algebra with target-side map `lam` and source-side map `rho` on an additive group. -/
structure Act (lam rho : D →+* A) (X : Type) [AddCommGroup X] where
  d : D → X → X
  a : A → X → X
  d_add : ∀ c x y, d c (x + y) = d c x + d c y
  d_addl : ∀ c c' x, d (c + c') x = d c x + d c' x
  d_one : ∀ x, d 1 x = x
  d_mul : ∀ c c' x, d (c * c') x = d c (d c' x)
  a_add : ∀ z x y, a z (x + y) = a z x + a z y
  a_addl : ∀ z z' x, a (z + z') x = a z x + a z' x
  tgt : ∀ c z x, a (lam c * z) x = d c (a z x)
  src : ∀ c z x, a (rho c * z) x = a z (d c x)
  sq : ∀ z z' x, a z (a z' x) = 0

/-- The colour idempotent: `w` is the sum of the vertex idempotents of the sources. -/
structure Bip (lam rho : D →+* A) where
  w : D
  idem : w * w = w
  hr : rho w = 1
  hl : lam w = 0

/-- A dual basis for the pairing `(a, b) ↦ l (a * b)` over the source side. -/
structure Dual (rho : D →+* A) where
  n : ℕ
  u : Fin n → A
  v : Fin n → A
  l : A →+ D
  lin : ∀ c z, l (rho c * z) = c * l z
  exp1 : ∀ z, ∑ i, rho (l (z * v i)) * u i = z
  exp2 : ∀ z, ∑ i, rho (l (u i * z)) * v i = z

variable {lam rho : D →+* A} {X : Type} [AddCommGroup X] {X' : Type} [AddCommGroup X']

namespace Act
variable (α : Act lam rho X)

def dHom (c : D) : X →+ X := AddMonoidHom.mk' (α.d c) (α.d_add c)
def aHom (z : A) : X →+ X := AddMonoidHom.mk' (α.a z) (α.a_add z)
def aHomL (x : X) : A →+ X := AddMonoidHom.mk' (fun z => α.a z x) (fun z z' => α.a_addl z z' x)
def dHomL (x : X) : D →+ X := AddMonoidHom.mk' (fun c => α.d c x) (fun c c' => α.d_addl c c' x)

theorem d_zero (c : D) : α.d c 0 = 0 := map_zero (α.dHom c)
theorem a_zero (z : A) : α.a z 0 = 0 := map_zero (α.aHom z)
theorem a_zerol (x : X) : α.a 0 x = 0 := map_zero (α.aHomL x)
theorem d_zerol (x : X) : α.d 0 x = 0 := map_zero (α.dHomL x)
theorem d_neg (c : D) (x : X) : α.d c (-x) = -α.d c x := map_neg (α.dHom c) x
theorem a_neg (z : A) (x : X) : α.a z (-x) = -α.a z x := map_neg (α.aHom z) x
theorem d_sub (c : D) (x y : X) : α.d c (x - y) = α.d c x - α.d c y := map_sub (α.dHom c) x y
theorem d_subl (c c' : D) (x : X) : α.d (c - c') x = α.d c x - α.d c' x := map_sub (α.dHomL x) c c'
theorem a_sum {ι : Type} (s : Finset ι) (z : A) (x : ι → X) :
    α.a z (∑ i ∈ s, x i) = ∑ i ∈ s, α.a z (x i) := map_sum (α.aHom z) x s
theorem d_sum {ι : Type} (s : Finset ι) (c : D) (x : ι → X) :
    α.d c (∑ i ∈ s, x i) = ∑ i ∈ s, α.d c (x i) := map_sum (α.dHom c) x s
theorem a_suml {ι : Type} (s : Finset ι) (z : ι → A) (x : X) :
    α.a (∑ i ∈ s, z i) x = ∑ i ∈ s, α.a (z i) x := map_sum (α.aHomL x) z s

end Act

/-- The Casimir element of the dual basis commutes with the arrows. -/
theorem cas_inv (δ : Dual rho) (α : Act lam rho X) (f : A →+ X)
    (hf : ∀ c z, f (rho c * z) = α.d c (f z)) (b : A) :
    ∑ i, α.a (δ.u i) (f (b * δ.v i)) = ∑ i, α.a (b * δ.u i) (f (δ.v i)) := by
  have h1 : ∀ i, f (b * δ.v i) = ∑ j, α.d (δ.l (δ.u j * (b * δ.v i))) (f (δ.v j)) := by
    intro i
    have e := congrArg f (δ.exp2 (b * δ.v i))
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun j _ => hf _ _
  have h2 : ∀ j, ∑ i, α.a (rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i) (f (δ.v j)) =
      α.a (b * δ.u j) (f (δ.v j)) := by
    intro j
    have e : ∑ i, rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i = b * δ.u j := by
      have e' := δ.exp1 (δ.u j * b)
      simp only [mul_assoc] at e'
      rw [e', mul_comm]
    exact (α.a_suml _ _ _).symm.trans (congrArg (fun t => α.a t (f (δ.v j))) e)
  calc ∑ i, α.a (δ.u i) (f (b * δ.v i))
      = ∑ i, ∑ j, α.a (rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i) (f (δ.v j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h1 i, α.a_sum]
        exact Finset.sum_congr rfl fun j _ => (α.src _ _ _).symm
    _ = ∑ j, ∑ i, α.a (rho (δ.l (δ.u j * (b * δ.v i))) * δ.u i) (f (δ.v j)) := Finset.sum_comm
    _ = ∑ j, α.a (b * δ.u j) (f (δ.v j)) := Finset.sum_congr rfl fun j _ => h2 j

/-- The carrier of the sink reflection: the source part of `X` and the kernel of the collected incoming map. -/
def Plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) : AddSubgroup (X × (A →+ X)) where
  carrier := {p | α.d β.w p.1 = p.1 ∧ (∀ c z, p.2 (rho c * z) = α.d c (p.2 z)) ∧
    ∑ i, α.a (δ.u i) (p.2 (δ.v i)) = 0}
  zero_mem' := ⟨α.d_zero _, fun c _ => (α.d_zero c).symm, Finset.sum_eq_zero fun _ _ => α.a_zero _⟩
  add_mem' := by
    rintro p q ⟨hp1, hp2, hp3⟩ ⟨hq1, hq2, hq3⟩
    refine ⟨?_, ?_, ?_⟩
    · show α.d β.w (p.1 + q.1) = p.1 + q.1
      rw [α.d_add, hp1, hq1]
    · intro c z
      show p.2 (rho c * z) + q.2 (rho c * z) = α.d c (p.2 z + q.2 z)
      rw [α.d_add, hp2, hq2]
    · show ∑ i, α.a (δ.u i) (p.2 (δ.v i) + q.2 (δ.v i)) = 0
      simp only [α.a_add, Finset.sum_add_distrib, hp3, hq3, add_zero]
  neg_mem' := by
    rintro p ⟨hp1, hp2, hp3⟩
    refine ⟨?_, ?_, ?_⟩
    · show α.d β.w (-p.1) = -p.1
      rw [α.d_neg, hp1]
    · intro c z
      show -(p.2 (rho c * z)) = α.d c (-(p.2 z))
      rw [α.d_neg, hp2]
    · show ∑ i, α.a (δ.u i) (-(p.2 (δ.v i))) = 0
      simp only [α.a_neg, Finset.sum_neg_distrib, hp3, neg_zero]

theorem mem_Plus {β : Bip lam rho} {δ : Dual rho} {α : Act lam rho X} {p : X × (A →+ X)} :
    p ∈ Plus β δ α ↔ (α.d β.w p.1 = p.1 ∧ (∀ c z, p.2 (rho c * z) = α.d c (p.2 z)) ∧
      ∑ i, α.a (δ.u i) (p.2 (δ.v i)) = 0) := Iff.rfl

/-- The sink reflection: an action of the reversed species on `Plus`. -/
def plusAct (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) : Act rho lam (Plus β δ α) where
  d c p := ⟨(α.d c p.1.1, p.1.2.comp (AddMonoidHom.mulLeft (lam c))), by
    obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
    refine mem_Plus.2 ⟨?_, ?_, ?_⟩
    · show α.d β.w (α.d c p.1.1) = α.d c p.1.1
      rw [← α.d_mul, mul_comm, α.d_mul, h1]
    · intro c' z
      show p.1.2 (lam c * (rho c' * z)) = α.d c' (p.1.2 (lam c * z))
      rw [← h2, mul_left_comm]
    · show ∑ i, α.a (δ.u i) (p.1.2 (lam c * δ.v i)) = 0
      have e : ∑ i, α.a (lam c * δ.u i) (p.1.2 (δ.v i)) =
          α.d c (∑ i, α.a (δ.u i) (p.1.2 (δ.v i))) := by
        rw [α.d_sum]
        exact Finset.sum_congr rfl fun i _ => α.tgt _ _ _
      rw [cas_inv δ α p.1.2 h2 (lam c), e, h3, α.d_zero]⟩
  a z p := ⟨(p.1.2 z, 0), by
    obtain ⟨_, h2, _⟩ := mem_Plus.1 p.2
    refine mem_Plus.2 ⟨?_, fun c' _ => (α.d_zero c').symm, Finset.sum_eq_zero fun _ _ => α.a_zero _⟩
    show α.d β.w (p.1.2 z) = p.1.2 z
    rw [← h2, β.hr, one_mul]⟩
  d_add c p q := Subtype.ext (Prod.ext (α.d_add c p.1.1 q.1.1) (AddMonoidHom.ext fun _ => rfl))
  d_addl c c' p := Subtype.ext (Prod.ext (α.d_addl c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c + c') * z) = p.1.2 (lam c * z) + p.1.2 (lam c' * z)
    rw [map_add, add_mul, map_add]))
  d_one p := Subtype.ext (Prod.ext (α.d_one p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam 1 * z) = p.1.2 z
    rw [map_one, one_mul]))
  d_mul c c' p := Subtype.ext (Prod.ext (α.d_mul c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c * c') * z) = p.1.2 (lam c' * (lam c * z))
    rw [map_mul lam c c', mul_comm (lam c) (lam c'), mul_assoc]))
  a_add z p q := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  a_addl z z' p := Subtype.ext (Prod.ext (map_add p.1.2 z z') (add_zero 0).symm)
  tgt c z p := Subtype.ext (Prod.ext ((mem_Plus.1 p.2).2.1 c z) (AddMonoidHom.ext fun _ => rfl))
  src c z p := Subtype.ext (Prod.ext rfl rfl)
  sq z z' p := Subtype.ext (Prod.ext rfl rfl)

/-- `α'` (an action of the reversed species on `X'`) is a sink reflection of `α`: the source parts are identified and
`0 → (sink part of X') → Hom(A, source part of X) → (sink part of X) → 0` is exact. -/
structure Refl (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (α' : Act rho lam X') where
  p : X →+ X'
  p' : X' →+ X
  p'p : ∀ x, p' (p x) = α.d β.w x
  pp' : ∀ y, p (p' y) = α'.d β.w y
  pd : ∀ c x, p (α.d c x) = α'.d c (p x)
  p'd : ∀ c y, p' (α'.d c y) = α.d c (p' y)
  pw : ∀ x, α'.d β.w (p x) = p x
  p'w : ∀ y, α.d β.w (p' y) = p' y
  inj : ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0
  zero : ∀ y, ∑ i, α.a (δ.u i) (p' (α'.a (δ.v i) y)) = 0
  ex : ∀ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) → ∑ i, α.a (δ.u i) (g (δ.v i)) = 0 →
    ∃ y, α'.d β.w y = 0 ∧ ∀ z, p' (α'.a z y) = g z
  onto : ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
    ∑ i, α.a (δ.u i) (g (δ.v i)) = x

variable {β : Bip lam rho} {δ : Dual rho} {α : Act lam rho X} {α' : Act rho lam X'}

/-- The comparison map of a sink reflection with the kernel construction. -/
def theta (R : Refl β δ α α') : X' →+ Plus β δ α :=
  AddMonoidHom.mk' (fun y => ⟨(R.p' y, R.p'.comp (α'.aHomL y)), mem_Plus.2 ⟨R.p'w y, fun c z => by
      show R.p' (α'.a (rho c * z) y) = α.d c (R.p' (α'.a z y))
      rw [α'.tgt, R.p'd], R.zero y⟩⟩)
    (fun y y' => Subtype.ext (Prod.ext (map_add R.p' y y') (AddMonoidHom.ext fun z => by
      show R.p' (α'.a z (y + y')) = R.p' (α'.a z y) + R.p' (α'.a z y')
      rw [α'.a_add, map_add])))

theorem theta_d (R : Refl β δ α α') (c : D) (y : X') :
    theta R (α'.d c y) = (plusAct β δ α).d c (theta R y) :=
  Subtype.ext (Prod.ext (R.p'd c y) (AddMonoidHom.ext fun z => by
    show R.p' (α'.a z (α'.d c y)) = R.p' (α'.a (lam c * z) y)
    rw [α'.src]))

theorem theta_a (R : Refl β δ α α') (z : A) (y : X') :
    theta R (α'.a z y) = (plusAct β δ α).a z (theta R y) :=
  Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z' => by
    show R.p' (α'.a z' (α'.a z y)) = 0
    rw [α'.sq, map_zero]))

theorem theta_injective (R : Refl β δ α α') : Function.Injective (theta R) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h1 : R.p' y = 0 := congrArg (fun q : Plus β δ α => q.1.1) hy
  have h2 : ∀ z, R.p' (α'.a z y) = 0 := fun z => congrArg (fun q : Plus β δ α => q.1.2 z) hy
  apply R.inj y
  · rw [← R.pp', h1, map_zero]
  · intro z
    have e : α'.a z y = α'.d β.w (α'.a z y) := by
      rw [← α'.tgt, β.hr, one_mul]
    rw [e, ← R.pp', h2, map_zero]

theorem theta_surjective (R : Refl β δ α α') : Function.Surjective (theta R) := by
  rintro ⟨⟨x, g⟩, hq⟩
  obtain ⟨h1, h2, h3⟩ := mem_Plus.1 hq
  obtain ⟨y0, hy0, hg⟩ := R.ex g h2 h3
  refine ⟨R.p x + y0, Subtype.ext (Prod.ext ?_ (AddMonoidHom.ext fun z => ?_))⟩
  · show R.p' (R.p x + y0) = x
    have e0 : R.p' y0 = 0 := by rw [← R.p'w, ← R.p'd, hy0, map_zero]
    rw [map_add, R.p'p, e0, add_zero]
    exact h1
  · show R.p' (α'.a z (R.p x + y0)) = g z
    have e1 : α'.a z (R.p x) = 0 := by
      rw [← R.pw, ← α'.src, β.hl, zero_mul, α'.a_zerol]
    rw [α'.a_add, e1, zero_add, hg]

/-- The kernel construction is a sink reflection as soon as the collected incoming map is onto. -/
def reflPlus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
      ∑ i, α.a (δ.u i) (g (δ.v i)) = x) : Refl β δ α (plusAct β δ α) where
  p := AddMonoidHom.mk' (fun x => ⟨(α.d β.w x, 0), mem_Plus.2 ⟨by
      show α.d β.w (α.d β.w x) = α.d β.w x
      rw [← α.d_mul, β.idem], fun c _ => (α.d_zero c).symm,
      Finset.sum_eq_zero fun _ _ => α.a_zero _⟩⟩)
    (fun x y => Subtype.ext (Prod.ext (α.d_add _ x y) (add_zero 0).symm))
  p' := (AddMonoidHom.fst X (A →+ X)).comp (Plus β δ α).subtype
  p'p _ := rfl
  pp' y := Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z => by
    show (0 : X) = y.1.2 (lam β.w * z)
    rw [β.hl, zero_mul, map_zero]))
  pd c x := Subtype.ext (Prod.ext (by
    show α.d β.w (α.d c x) = α.d c (α.d β.w x)
    rw [← α.d_mul, ← α.d_mul, mul_comm]) (AddMonoidHom.ext fun _ => rfl))
  p'd _ _ := rfl
  pw x := Subtype.ext (Prod.ext (by
    show α.d β.w (α.d β.w x) = α.d β.w x
    rw [← α.d_mul, β.idem]) (AddMonoidHom.ext fun _ => rfl))
  p'w y := (mem_Plus.1 y.2).1
  inj y hw ha := Subtype.ext (Prod.ext
    ((mem_Plus.1 y.2).1.symm.trans (congrArg (fun q : Plus β δ α => q.1.1) hw))
    (AddMonoidHom.ext fun z => congrArg (fun q : Plus β δ α => q.1.1) (ha z)))
  zero y := (mem_Plus.1 y.2).2.2
  ex g hg hq := ⟨⟨(0, g), mem_Plus.2 ⟨α.d_zero _, hg, hq⟩⟩,
    Subtype.ext (Prod.ext (α.d_zero _) (AddMonoidHom.ext fun z => by
      show g (lam β.w * z) = 0
      rw [β.hl, zero_mul, map_zero])), fun _ => rfl⟩
  onto := h

/-! ### The source reflection: the cokernel construction -/

/-- Pairs (element of the kept part, source-side linear map). -/
def T (β : Bip lam rho) (α' : Act rho lam X') : AddSubgroup (X' × (A →+ X')) where
  carrier := {p | α'.d β.w p.1 = p.1 ∧ ∀ c z, p.2 (rho c * z) = α'.d c (p.2 z)}
  zero_mem' := ⟨α'.d_zero _, fun c _ => (α'.d_zero c).symm⟩
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    · show α'.d β.w (p.1 + q.1) = p.1 + q.1
      rw [α'.d_add, hp1, hq1]
    · intro c z
      show p.2 (rho c * z) + q.2 (rho c * z) = α'.d c (p.2 z + q.2 z)
      rw [α'.d_add, hp2, hq2]
  neg_mem' := by
    rintro p ⟨hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · show α'.d β.w (-p.1) = -p.1
      rw [α'.d_neg, hp1]
    · intro c z
      show -(p.2 (rho c * z)) = α'.d c (-(p.2 z))
      rw [α'.d_neg, hp2]

theorem mem_T {β : Bip lam rho} {α' : Act rho lam X'} {p : X' × (A →+ X')} :
    p ∈ T β α' ↔ (α'.d β.w p.1 = p.1 ∧ ∀ c z, p.2 (rho c * z) = α'.d c (p.2 z)) := Iff.rfl

/-- The image of the curried arrow map. -/
def N (β : Bip lam rho) (α' : Act rho lam X') : AddSubgroup (T β α') where
  carrier := {p | p.1.1 = 0 ∧ ∃ y, ∀ z, p.1.2 z = α'.a z y}
  zero_mem' := ⟨rfl, 0, fun z => (α'.a_zero z).symm⟩
  add_mem' := by
    rintro p q ⟨hp1, y, hy⟩ ⟨hq1, y', hy'⟩
    refine ⟨?_, y + y', fun z => ?_⟩
    · show p.1.1 + q.1.1 = 0
      rw [hp1, hq1, add_zero]
    · show p.1.2 z + q.1.2 z = α'.a z (y + y')
      rw [α'.a_add, hy, hy']
  neg_mem' := by
    rintro p ⟨hp1, y, hy⟩
    refine ⟨?_, -y, fun z => ?_⟩
    · show -p.1.1 = 0
      rw [hp1, neg_zero]
    · show -(p.1.2 z) = α'.a z (-y)
      rw [α'.a_neg, hy]

theorem mem_N {β : Bip lam rho} {α' : Act rho lam X'} {p : T β α'} :
    p ∈ N β α' ↔ (p.1.1 = 0 ∧ ∃ y, ∀ z, p.1.2 z = α'.a z y) := Iff.rfl

/-- The carrier of the source reflection: kept part and cokernel of the curried arrow map. -/
abbrev Minus (β : Bip lam rho) (α' : Act rho lam X') : Type := T β α' ⧸ N β α'

def dT (β : Bip lam rho) (α' : Act rho lam X') (c : D) : T β α' →+ T β α' :=
  AddMonoidHom.mk' (fun p => ⟨(α'.d c p.1.1, p.1.2.comp (AddMonoidHom.mulLeft (lam c))), by
      obtain ⟨h1, h2⟩ := mem_T.1 p.2
      refine mem_T.2 ⟨?_, ?_⟩
      · show α'.d β.w (α'.d c p.1.1) = α'.d c p.1.1
        rw [← α'.d_mul, mul_comm, α'.d_mul, h1]
      · intro c' z
        show p.1.2 (lam c * (rho c' * z)) = α'.d c' (p.1.2 (lam c * z))
        rw [← h2, mul_left_comm]⟩)
    (fun p q => Subtype.ext (Prod.ext (α'.d_add c p.1.1 q.1.1) (AddMonoidHom.ext fun _ => rfl)))

def eta (δ : Dual rho) (α' : Act rho lam X') (z : A) (y : X') : A →+ X' :=
  (α'.dHomL y).comp (δ.l.comp (AddMonoidHom.mulLeft z))

theorem eta_apply (δ : Dual rho) (α' : Act rho lam X') (z z' : A) (y : X') :
    eta δ α' z y z' = α'.d (δ.l (z * z')) y := rfl

def aT (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z : A) : T β α' →+ T β α' :=
  AddMonoidHom.mk' (fun p => ⟨(0, eta δ α' z p.1.1), mem_T.2 ⟨α'.d_zero _, fun c z' => by
      show eta δ α' z p.1.1 (rho c * z') = α'.d c (eta δ α' z p.1.1 z')
      rw [eta_apply, eta_apply, mul_left_comm, δ.lin, α'.d_mul]⟩⟩)
    (fun p q => Subtype.ext (Prod.ext (add_zero 0).symm (AddMonoidHom.ext fun z' => by
      show α'.d (δ.l (z * z')) (p.1.1 + q.1.1) =
        α'.d (δ.l (z * z')) p.1.1 + α'.d (δ.l (z * z')) q.1.1
      rw [α'.d_add])))

theorem dT_N (β : Bip lam rho) (α' : Act rho lam X') (c : D) :
    N β α' ≤ (N β α').comap (dT β α' c) := by
  intro p hp
  obtain ⟨h0, y, hy⟩ := mem_N.1 hp
  show dT β α' c p ∈ N β α'
  refine mem_N.2 ⟨?_, α'.d c y, fun z => ?_⟩
  · show α'.d c p.1.1 = 0
    rw [h0, α'.d_zero]
  · show p.1.2 (lam c * z) = α'.a z (α'.d c y)
    rw [hy, α'.src]

theorem aT_N (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z : A) :
    N β α' ≤ (N β α').comap (aT β δ α' z) := by
  intro p hp
  obtain ⟨h0, -⟩ := mem_N.1 hp
  show aT β δ α' z p ∈ N β α'
  refine mem_N.2 ⟨rfl, 0, fun z' => ?_⟩
  show α'.d (δ.l (z * z')) p.1.1 = α'.a z' 0
  rw [h0, α'.d_zero, α'.a_zero]

theorem dT_addl (β : Bip lam rho) (α' : Act rho lam X') (c c' : D) (p : T β α') :
    dT β α' (c + c') p = dT β α' c p + dT β α' c' p :=
  Subtype.ext (Prod.ext (α'.d_addl c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c + c') * z) = p.1.2 (lam c * z) + p.1.2 (lam c' * z)
    rw [map_add, add_mul, map_add]))

theorem dT_one (β : Bip lam rho) (α' : Act rho lam X') (p : T β α') : dT β α' 1 p = p :=
  Subtype.ext (Prod.ext (α'.d_one p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam 1 * z) = p.1.2 z
    rw [map_one, one_mul]))

theorem dT_mul (β : Bip lam rho) (α' : Act rho lam X') (c c' : D) (p : T β α') :
    dT β α' (c * c') p = dT β α' c (dT β α' c' p) :=
  Subtype.ext (Prod.ext (α'.d_mul c c' p.1.1) (AddMonoidHom.ext fun z => by
    show p.1.2 (lam (c * c') * z) = p.1.2 (lam c' * (lam c * z))
    rw [map_mul lam c c', mul_comm (lam c) (lam c'), mul_assoc]))

theorem aT_addl (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z z' : A) (p : T β α') :
    aT β δ α' (z + z') p = aT β δ α' z p + aT β δ α' z' p :=
  Subtype.ext (Prod.ext (add_zero 0).symm (AddMonoidHom.ext fun z'' => by
    show α'.d (δ.l ((z + z') * z'')) p.1.1 =
      α'.d (δ.l (z * z'')) p.1.1 + α'.d (δ.l (z' * z'')) p.1.1
    rw [add_mul, map_add, α'.d_addl]))

theorem aT_tgt (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (z : A) (p : T β α') :
    aT β δ α' (lam c * z) p = dT β α' c (aT β δ α' z p) :=
  Subtype.ext (Prod.ext (α'.d_zero c).symm (AddMonoidHom.ext fun z' => by
    show α'.d (δ.l (lam c * z * z')) p.1.1 = α'.d (δ.l (z * (lam c * z'))) p.1.1
    rw [mul_assoc, mul_left_comm]))

theorem aT_src (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (z : A) (p : T β α') :
    aT β δ α' (rho c * z) p = aT β δ α' z (dT β α' c p) :=
  Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z' => by
    show α'.d (δ.l (rho c * z * z')) p.1.1 = α'.d (δ.l (z * z')) (α'.d c p.1.1)
    rw [mul_assoc, δ.lin, mul_comm c, α'.d_mul]))

theorem aT_sq (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (z z' : A) (p : T β α') :
    aT β δ α' z (aT β δ α' z' p) = 0 :=
  Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun _ => α'.d_zero _))

/-- The source reflection: an action of the reversed species on the cokernel construction. -/
def minusAct (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') : Act lam rho (Minus β α') where
  d c x := QuotientAddGroup.map (N β α') (N β α') (dT β α' c) (dT_N β α' c) x
  a z x := QuotientAddGroup.map (N β α') (N β α') (aT β δ α' z) (aT_N β δ α' z) x
  d_add c x y := map_add _ x y
  d_addl c c' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (dT_addl β α' c c' p)
  d_one x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (dT_one β α' p)
  d_mul c c' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (dT_mul β α' c c' p)
  a_add z x y := map_add _ x y
  a_addl z z' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (aT_addl β δ α' z z' p)
  tgt c z x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (aT_tgt β δ α' c z p)
  src c z x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β α')) (aT_src β δ α' c z p)
  sq z z' x := by
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (congrArg (QuotientAddGroup.mk' (N β α')) (aT_sq β δ α' z z' p)).trans (map_zero _)

def fstT (β : Bip lam rho) (α' : Act rho lam X') : T β α' →+ X' :=
  (AddMonoidHom.fst X' (A →+ X')).comp (T β α').subtype

def sndT (β : Bip lam rho) (α' : Act rho lam X') (z : A) : T β α' →+ X' :=
  AddMonoidHom.mk' (fun p => p.1.2 z) (fun _ _ => rfl)

def inT (β : Bip lam rho) (α' : Act rho lam X') : X' →+ T β α' :=
  AddMonoidHom.mk' (fun y => ⟨(α'.d β.w y, 0), mem_T.2 ⟨by
      show α'.d β.w (α'.d β.w y) = α'.d β.w y
      rw [← α'.d_mul, β.idem], fun c _ => (α'.d_zero c).symm⟩⟩)
    (fun y y' => Subtype.ext (Prod.ext (α'.d_add _ y y') (add_zero 0).symm))

theorem sum_aT (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : A →+ X')
    (hh : ∀ c z, h (rho c * z) = α'.d c (h z)) :
    ∑ i, aT β δ α' (δ.u i) (inT β α' (h (δ.v i))) =
      (⟨(0, h), mem_T.2 ⟨α'.d_zero _, hh⟩⟩ : T β α') := by
  refine Subtype.ext (Prod.ext ?_ (AddMonoidHom.ext fun z => ?_))
  · have e := map_sum (fstT β α') (fun i => aT β δ α' (δ.u i) (inT β α' (h (δ.v i)))) Finset.univ
    exact e.trans (Finset.sum_eq_zero fun _ _ => rfl)
  · have e := map_sum (sndT β α' z) (fun i => aT β δ α' (δ.u i) (inT β α' (h (δ.v i)))) Finset.univ
    refine e.trans ?_
    show ∑ i, α'.d (δ.l (δ.u i * z)) (α'.d β.w (h (δ.v i))) = h z
    have e2 : ∀ i, α'.d (δ.l (δ.u i * z)) (α'.d β.w (h (δ.v i))) =
        h (rho (δ.l (δ.u i * z)) * δ.v i) := by
      intro i
      rw [← hh β.w, β.hr, one_mul, hh]
    exact (Finset.sum_congr rfl fun i _ => e2 i).trans
      ((map_sum h (fun i => rho (δ.l (δ.u i * z)) * δ.v i) Finset.univ).symm.trans
        (congrArg h (δ.exp2 z)))

def pM (β : Bip lam rho) (α' : Act rho lam X') : Minus β α' →+ X' :=
  QuotientAddGroup.lift (N β α') (fstT β α') (fun _ hp => AddMonoidHom.mem_ker.2 (mem_N.1 hp).1)

def pM' (β : Bip lam rho) (α' : Act rho lam X') : X' →+ Minus β α' :=
  (QuotientAddGroup.mk' (N β α')).comp (inT β α')

theorem pM'_pM (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (x : Minus β α') :
    pM' β α' (pM β α' x) = (minusAct β δ α').d β.w x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : inT β α' q.1.1 = dT β α' β.w q :=
    Subtype.ext (Prod.ext rfl (AddMonoidHom.ext fun z => by
      show (0 : X') = q.1.2 (lam β.w * z)
      rw [β.hl, zero_mul, map_zero]))
  exact congrArg (QuotientAddGroup.mk' (N β α')) e

theorem pM_d (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (x : Minus β α') :
    pM β α' ((minusAct β δ α').d c x) = α'.d c (pM β α' x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  rfl

theorem pM'_d (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (c : D) (y : X') :
    pM' β α' (α'.d c y) = (minusAct β δ α').d c (pM' β α' y) := by
  have e : inT β α' (α'.d c y) = dT β α' c (inT β α' y) :=
    Subtype.ext (Prod.ext (by
      show α'.d β.w (α'.d c y) = α'.d c (α'.d β.w y)
      rw [← α'.d_mul, ← α'.d_mul, mul_comm]) (AddMonoidHom.ext fun _ => rfl))
  exact congrArg (QuotientAddGroup.mk' (N β α')) e

theorem sumM (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : A →+ X')
    (hh : ∀ c z, h (rho c * z) = α'.d c (h z)) :
    ∑ i, (minusAct β δ α').a (δ.u i) (pM' β α' (h (δ.v i))) =
      QuotientAddGroup.mk' (N β α') ⟨(0, h), mem_T.2 ⟨α'.d_zero _, hh⟩⟩ := by
  have e := map_sum (QuotientAddGroup.mk' (N β α'))
    (fun i => aT β δ α' (δ.u i) (inT β α' (h (δ.v i)))) Finset.univ
  exact e.symm.trans (congrArg (QuotientAddGroup.mk' (N β α')) (sum_aT β δ α' h hh))

/-- The cokernel construction is a source reflection as soon as the curried arrow map is injective on the reflected part:
`α'` is then a sink reflection of it. -/
def reflMinus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X')
    (h : ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0) :
    Refl β δ (minusAct β δ α') α' where
  p := pM β α'
  p' := pM' β α'
  p'p := pM'_pM β δ α'
  pp' _ := rfl
  pd := pM_d β δ α'
  p'd := pM'_d β δ α'
  pw x := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (mem_T.1 q.2).1
  p'w y := by
    have e : dT β α' β.w (inT β α' y) = inT β α' y :=
      Subtype.ext (Prod.ext (by
        show α'.d β.w (α'.d β.w y) = α'.d β.w y
        rw [← α'.d_mul, β.idem]) (AddMonoidHom.ext fun _ => rfl))
    exact congrArg (QuotientAddGroup.mk' (N β α')) e
  inj := h
  zero y := (sumM β δ α' (α'.aHomL y) (fun c z => α'.tgt c z y)).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (mem_N.2 ⟨rfl, y, fun _ => rfl⟩))
  ex g hg hq := by
    have hgw : ∀ z, g z = pM' β α' (pM β α' (g z)) := fun z => by
      rw [pM'_pM β δ α', ← hg, β.hr, one_mul]
    have h1 : ∀ c z, (pM β α').comp g (rho c * z) = α'.d c ((pM β α').comp g z) := fun c z => by
      show pM β α' (g (rho c * z)) = α'.d c (pM β α' (g z))
      rw [hg, pM_d β δ α']
    have h2 : ∑ i, (minusAct β δ α').a (δ.u i) (g (δ.v i)) =
        QuotientAddGroup.mk' (N β α') ⟨(0, (pM β α').comp g), mem_T.2 ⟨α'.d_zero _, h1⟩⟩ := by
      rw [← sumM β δ α' ((pM β α').comp g) h1]
      exact Finset.sum_congr rfl fun i _ => congrArg ((minusAct β δ α').a (δ.u i)) (hgw (δ.v i))
    rw [h2] at hq
    obtain ⟨-, y, hy⟩ := mem_N.1 ((QuotientAddGroup.eq_zero_iff _).1 hq)
    refine ⟨y - α'.d β.w y, ?_, fun z => ?_⟩
    · rw [α'.d_sub, ← α'.d_mul, β.idem, sub_self]
    · have e : α'.a z (y - α'.d β.w y) = pM β α' (g z) := by
        have e3 : α'.a z (α'.d β.w y) = 0 := by rw [← α'.src, β.hl, zero_mul, α'.a_zerol]
        have e4 : α'.a z (y - α'.d β.w y) = α'.a z y - α'.a z (α'.d β.w y) :=
          map_sub (α'.aHom z) _ _
        rw [e4, e3, sub_zero]
        exact (hy z).symm
      rw [e]
      exact (hgw z).symm
  onto x hx := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hx' : QuotientAddGroup.mk' (N β α') (dT β α' β.w q) = 0 := hx
    have hq0 : q.1.1 = 0 :=
      (mem_T.1 q.2).1.symm.trans (mem_N.1 ((QuotientAddGroup.eq_zero_iff (dT β α' β.w q)).1 hx')).1
    refine ⟨(pM' β α').comp q.1.2, fun c z => ?_, ?_⟩
    · show pM' β α' (q.1.2 (rho c * z)) = (minusAct β δ α').d c (pM' β α' (q.1.2 z))
      rw [(mem_T.1 q.2).2, pM'_d β δ α']
    · refine (sumM β δ α' q.1.2 (mem_T.1 q.2).2).trans ?_
      exact congrArg (QuotientAddGroup.mk' (N β α')) (Subtype.ext (Prod.ext hq0.symm rfl))

def psiT (R : Refl β δ α α') : T β α' →+ X :=
  AddMonoidHom.mk' (fun q => R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))))
    (fun q q' => by
      show R.p' (q.1.1 + q'.1.1) + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i) + q'.1.2 (δ.v i))) =
        (R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i)))) +
          (R.p' q'.1.1 + ∑ i, α.a (δ.u i) (R.p' (q'.1.2 (δ.v i))))
      simp only [map_add, α.a_add, Finset.sum_add_distrib]
      abel)

theorem psiT_N (R : Refl β δ α α') : N β α' ≤ (psiT R).ker := by
  intro q hq
  obtain ⟨h0, y, hy⟩ := mem_N.1 hq
  show R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))) = 0
  rw [h0, map_zero, zero_add]
  simp only [hy]
  exact R.zero y

def psi (R : Refl β δ α α') : Minus β α' →+ X := QuotientAddGroup.lift (N β α') (psiT R) (psiT_N R)

theorem psi_lin (R : Refl β δ α α') (q : T β α') (c : D) (z : A) :
    (R.p'.comp q.1.2) (rho c * z) = α.d c ((R.p'.comp q.1.2) z) := by
  show R.p' (q.1.2 (rho c * z)) = α.d c (R.p' (q.1.2 z))
  rw [(mem_T.1 q.2).2, R.p'd]

theorem psi_d (R : Refl β δ α α') (c : D) (x : Minus β α') :
    psi R ((minusAct β δ α').d c x) = α.d c (psi R x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e1 := cas_inv δ α (R.p'.comp q.1.2) (psi_lin R q) (lam c)
  have e2 : ∑ i, α.a (lam c * δ.u i) ((R.p'.comp q.1.2) (δ.v i)) =
      α.d c (∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (δ.v i))) := by
    rw [α.d_sum]
    exact Finset.sum_congr rfl fun i _ => α.tgt _ _ _
  show R.p' (α'.d c q.1.1) + ∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (lam c * δ.v i)) =
    α.d c (R.p' q.1.1 + ∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (δ.v i)))
  rw [e1, e2, R.p'd, α.d_add]

theorem psi_a (R : Refl β δ α α') (z : A) (x : Minus β α') :
    psi R ((minusAct β δ α').a z x) = α.a z (psi R x) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  show R.p' 0 + ∑ i, α.a (δ.u i) (R.p' (α'.d (δ.l (z * δ.v i)) q.1.1)) =
    α.a z (R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))))
  have e1 : ∑ i, α.a (δ.u i) (R.p' (α'.d (δ.l (z * δ.v i)) q.1.1)) = α.a z (R.p' q.1.1) := by
    have e : ∀ i, α.a (δ.u i) (R.p' (α'.d (δ.l (z * δ.v i)) q.1.1)) =
        α.a (rho (δ.l (z * δ.v i)) * δ.u i) (R.p' q.1.1) := fun i => by
      rw [R.p'd, α.src]
    exact (Finset.sum_congr rfl fun i _ => e i).trans
      ((α.a_suml _ _ _).symm.trans (congrArg (fun t => α.a t (R.p' q.1.1)) (δ.exp1 z)))
  have e2 : α.a z (∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i)))) = 0 := by
    rw [α.a_sum]
    exact Finset.sum_eq_zero fun i _ => α.sq _ _ _
  rw [map_zero, zero_add, e1, α.a_add, e2, add_zero]

theorem psi_injective (R : Refl β δ α α') : Function.Injective (psi R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' : R.p' q.1.1 + ∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i))) = 0 := hx
  have hb : α.d β.w (∑ i, α.a (δ.u i) (R.p' (q.1.2 (δ.v i)))) = 0 := by
    rw [α.d_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← α.tgt, β.hl, zero_mul, α.a_zerol]
  have h1 : R.p' q.1.1 = 0 := by
    have e := congrArg (α.d β.w) hx'
    rw [α.d_add, hb, add_zero, R.p'w, α.d_zero] at e
    exact e
  have h2 : ∑ i, α.a (δ.u i) ((R.p'.comp q.1.2) (δ.v i)) = 0 := by
    rw [h1, zero_add] at hx'
    exact hx'
  obtain ⟨y, -, hg⟩ := R.ex (R.p'.comp q.1.2) (psi_lin R q) h2
  have key : ∀ t : X', α'.d β.w t = t → R.p' t = 0 → t = 0 := fun t ht h0 => by
    rw [← ht, ← R.pp', h0, map_zero]
  refine (QuotientAddGroup.eq_zero_iff q).2 (mem_N.2 ⟨key _ (mem_T.1 q.2).1 h1, y, fun z => ?_⟩)
  have e : q.1.2 z - α'.a z y = 0 := by
    apply key
    · rw [α'.d_sub, ← (mem_T.1 q.2).2, β.hr, one_mul, ← α'.tgt, β.hr, one_mul]
    · rw [map_sub, hg]
      exact sub_self _
  exact sub_eq_zero.1 e

theorem psi_surjective (R : Refl β δ α α') : Function.Surjective (psi R) := by
  intro x
  obtain ⟨g, hg, hs⟩ := R.onto (x - α.d β.w x) (by rw [α.d_sub, ← α.d_mul, β.idem, sub_self])
  refine ⟨QuotientAddGroup.mk' (N β α') ⟨(R.p x, R.p.comp g), mem_T.2 ⟨R.pw x, fun c z => ?_⟩⟩, ?_⟩
  · show R.p (g (rho c * z)) = α'.d c (R.p (g z))
    rw [hg, R.pd]
  · show R.p' (R.p x) + ∑ i, α.a (δ.u i) (R.p' (R.p (g (δ.v i)))) = x
    have e : ∀ i, R.p' (R.p (g (δ.v i))) = g (δ.v i) := fun i => by
      rw [R.p'p, ← hg, β.hr, one_mul]
    simp only [e]
    rw [R.p'p, hs]
    abel

/-- on the class where the collected incoming map is onto, the source reflection of the sink
reflection is the module itself (an additive bijection commuting with both actions). -/
theorem G1_minus_plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
      ∑ i, α.a (δ.u i) (g (δ.v i)) = x) :
    ∃ e : Minus β (plusAct β δ α) ≃+ X,
      (∀ c x, e ((minusAct β δ (plusAct β δ α)).d c x) = α.d c (e x)) ∧
      (∀ z x, e ((minusAct β δ (plusAct β δ α)).a z x) = α.a z (e x)) :=
  ⟨AddEquiv.ofBijective (psi (reflPlus β δ α h)) ⟨psi_injective _, psi_surjective _⟩,
    fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩

/-- on the class where the curried arrow map is injective on the reflected part, the sink
reflection of the source reflection is the module itself. -/
theorem G1_plus_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X')
    (h : ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0) :
    ∃ e : X' ≃+ Plus β δ (minusAct β δ α'),
      (∀ c y, e (α'.d c y) = (plusAct β δ (minusAct β δ α')).d c (e y)) ∧
      (∀ z y, e (α'.a z y) = (plusAct β δ (minusAct β δ α')).a z (e y)) :=
  ⟨AddEquiv.ofBijective (theta (reflMinus β δ α' h)) ⟨theta_injective _, theta_surjective _⟩,
    fun c y => theta_d _ c y, fun z y => theta_a _ z y⟩

/-- The sink reflection always lies in the class where the curried arrow map is injective on the reflected part. -/
theorem plus_into (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (y : Plus β δ α)
    (hw : (plusAct β δ α).d β.w y = 0) (ha : ∀ z, (plusAct β δ α).a z y = 0) : y = 0 :=
  Subtype.ext (Prod.ext
    ((mem_Plus.1 y.2).1.symm.trans (congrArg (fun q : Plus β δ α => q.1.1) hw))
    (AddMonoidHom.ext fun z => congrArg (fun q : Plus β δ α => q.1.1) (ha z)))

/-! ## Stage 2: equivariant maps, the two reflections on maps, naturality of the two comparison maps -/

variable {Y : Type} [AddCommGroup Y] {Y' : Type} [AddCommGroup Y'] {Z : Type} [AddCommGroup Z]

/-- An additive map commuting with both actions. -/
structure Equi (α : Act lam rho X) (γ : Act lam rho Y) (h : X →+ Y) : Prop where
  d : ∀ c x, h (α.d c x) = γ.d c (h x)
  a : ∀ z x, h (α.a z x) = γ.a z (h x)

theorem Equi.id (α : Act lam rho X) : Equi α α (AddMonoidHom.id X) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Equi.comp {α : Act lam rho X} {γ : Act lam rho Y} {ζ : Act lam rho Z} {h : X →+ Y} {h' : Y →+ Z}
    (hh : Equi α γ h) (hh' : Equi γ ζ h') : Equi α ζ (h'.comp h) :=
  ⟨fun c x => by
      show h' (h (α.d c x)) = ζ.d c (h' (h x))
      rw [hh.d, hh'.d],
    fun z x => by
      show h' (h (α.a z x)) = ζ.a z (h' (h x))
      rw [hh.a, hh'.a]⟩

theorem Equi.symm {α : Act lam rho X} {γ : Act lam rho Y} (e : X ≃+ Y) (he : Equi α γ e.toAddMonoidHom) :
    Equi γ α e.symm.toAddMonoidHom :=
  ⟨fun c y => by
      show e.symm (γ.d c y) = α.d c (e.symm y)
      have h1 : e (α.d c (e.symm y)) = γ.d c (e (e.symm y)) := he.d c (e.symm y)
      rw [e.apply_symm_apply] at h1
      rw [← h1, e.symm_apply_apply],
    fun z y => by
      show e.symm (γ.a z y) = α.a z (e.symm y)
      have h1 : e (α.a z (e.symm y)) = γ.a z (e (e.symm y)) := he.a z (e.symm y)
      rw [e.apply_symm_apply] at h1
      rw [← h1, e.symm_apply_apply]⟩

/-- Isomorphic actions. -/
def Iso (α : Act lam rho X) (γ : Act lam rho Y) : Prop := ∃ e : X ≃+ Y, Equi α γ e.toAddMonoidHom

theorem Iso.refl (α : Act lam rho X) : Iso α α := Exists.intro (AddEquiv.refl X) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Iso.symm {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) : Iso γ α := by
  obtain ⟨e, he⟩ := h
  exact Exists.intro e.symm (Equi.symm e he)

theorem Iso.trans {α : Act lam rho X} {γ : Act lam rho Y} {ζ : Act lam rho Z} (h : Iso α γ) (h' : Iso γ ζ) :
    Iso α ζ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact Exists.intro (e.trans e') ⟨fun c x => (he.comp he').d c x, fun z x => (he.comp he').a z x⟩

/-- The class where the collected incoming map is onto. -/
def Onto (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) : Prop :=
  ∀ x, α.d β.w x = 0 → ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
    ∑ i, α.a (δ.u i) (g (δ.v i)) = x

/-- The class where the curried arrow map is injective on the reflected part. -/
def Into (β : Bip lam rho) (α' : Act rho lam X') : Prop :=
  ∀ y, α'.d β.w y = 0 → (∀ z, α'.a z y = 0) → y = 0

/-- The sink reflection on maps. -/
def plusMap (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} (h : X →+ Y)
    (hh : Equi α γ h) : Plus β δ α →+ Plus β δ γ :=
  AddMonoidHom.mk' (fun p => ⟨(h p.1.1, h.comp p.1.2), by
      obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
      refine mem_Plus.2 ⟨?_, ?_, ?_⟩
      · show γ.d β.w (h p.1.1) = h p.1.1
        rw [← hh.d, h1]
      · intro c z
        show h (p.1.2 (rho c * z)) = γ.d c (h (p.1.2 z))
        rw [h2, hh.d]
      · show ∑ i, γ.a (δ.u i) (h (p.1.2 (δ.v i))) = 0
        have e : ∑ i, γ.a (δ.u i) (h (p.1.2 (δ.v i))) = h (∑ i, α.a (δ.u i) (p.1.2 (δ.v i))) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => (hh.a _ _).symm
        rw [e, h3, map_zero]⟩)
    (fun p q => Subtype.ext (Prod.ext (map_add h p.1.1 q.1.1)
      (AddMonoidHom.ext fun z => map_add h (p.1.2 z) (q.1.2 z))))

theorem plusMap_equi (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} (h : X →+ Y)
    (hh : Equi α γ h) : Equi (plusAct β δ α) (plusAct β δ γ) (plusMap β δ h hh) :=
  ⟨fun c p => Subtype.ext (Prod.ext (hh.d c p.1.1) rfl),
    fun z p => Subtype.ext (Prod.ext rfl (AddMonoidHom.comp_zero h))⟩

theorem plusMap_comp' (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y}
    {ζ : Act lam rho Z} {h : X →+ Y} {h' : Y →+ Z} {k : X →+ Z} (hh : Equi α γ h) (hh' : Equi γ ζ h')
    (hk : Equi α ζ k) (e : ∀ x, k x = h' (h x)) (p : Plus β δ α) :
    plusMap β δ k hk p = plusMap β δ h' hh' (plusMap β δ h hh p) :=
  Subtype.ext (Prod.ext (e p.1.1) (AddMonoidHom.ext fun z => e (p.1.2 z)))

theorem plusMap_id' (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {k : X →+ X}
    (hk : Equi α α k) (e : ∀ x, k x = x) (p : Plus β δ α) : plusMap β δ k hk p = p :=
  Subtype.ext (Prod.ext (e p.1.1) (AddMonoidHom.ext fun z => e (p.1.2 z)))

theorem plusMap_zero' (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} {k : X →+ Y}
    (hk : Equi α γ k) (e : ∀ x, k x = 0) (p : Plus β δ α) : plusMap β δ k hk p = 0 :=
  Subtype.ext (Prod.ext (e p.1.1) (AddMonoidHom.ext fun z => e (p.1.2 z)))

/-- The source reflection on representatives. -/
def tMap (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) : T β α' →+ T β γ' :=
  AddMonoidHom.mk' (fun p => ⟨(h p.1.1, h.comp p.1.2), by
      obtain ⟨h1, h2⟩ := mem_T.1 p.2
      refine mem_T.2 ⟨?_, ?_⟩
      · show γ'.d β.w (h p.1.1) = h p.1.1
        rw [← hh.d, h1]
      · intro c z
        show h (p.1.2 (rho c * z)) = γ'.d c (h (p.1.2 z))
        rw [h2, hh.d]⟩)
    (fun p q => Subtype.ext (Prod.ext (map_add h p.1.1 q.1.1)
      (AddMonoidHom.ext fun z => map_add h (p.1.2 z) (q.1.2 z))))

theorem tMap_N (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) : N β α' ≤ (N β γ').comap (tMap β h hh) := by
  intro p hp
  obtain ⟨h0, y, hy⟩ := mem_N.1 hp
  refine mem_N.2 ⟨?_, h y, fun z => ?_⟩
  · show h p.1.1 = 0
    rw [h0, map_zero]
  · show h (p.1.2 z) = γ'.a z (h y)
    rw [hy, hh.a]

/-- The source reflection on maps. -/
def minusMap (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) : Minus β α' →+ Minus β γ' :=
  QuotientAddGroup.map (N β α') (N β γ') (tMap β h hh) (tMap_N β h hh)

theorem minusMap_equi (β : Bip lam rho) (δ : Dual rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'}
    (h : X' →+ Y') (hh : Equi α' γ' h) :
    Equi (minusAct β δ α') (minusAct β δ γ') (minusMap β h hh) := by
  refine ⟨fun c x => ?_, fun z x => ?_⟩
  · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β γ')) (Subtype.ext (Prod.ext (hh.d c p.1.1) rfl))
  · obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk' (N β γ')) (Subtype.ext (Prod.ext (map_zero h)
      (AddMonoidHom.ext fun z' => hh.d (δ.l (z * z')) p.1.1)))

theorem minusMap_comp' (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} {Z' : Type}
    [AddCommGroup Z'] {ζ' : Act rho lam Z'} {h : X' →+ Y'} {h' : Y' →+ Z'} {k : X' →+ Z'}
    (hh : Equi α' γ' h) (hh' : Equi γ' ζ' h') (hk : Equi α' ζ' k) (e : ∀ x, k x = h' (h x))
    (q : Minus β α') : minusMap β k hk q = minusMap β h' hh' (minusMap β h hh q) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrArg (QuotientAddGroup.mk' (N β ζ'))
    (Subtype.ext (Prod.ext (e t.1.1) (AddMonoidHom.ext fun z => e (t.1.2 z))))

theorem minusMap_id' (β : Bip lam rho) {α' : Act rho lam X'} {k : X' →+ X'}
    (hk : Equi α' α' k) (e : ∀ x, k x = x) (q : Minus β α') : minusMap β k hk q = q := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrArg (QuotientAddGroup.mk' (N β α'))
    (Subtype.ext (Prod.ext (e t.1.1) (AddMonoidHom.ext fun z => e (t.1.2 z))))

theorem minusMap_zero' (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} {k : X' →+ Y'}
    (hk : Equi α' γ' k) (e : ∀ x, k x = 0) (q : Minus β α') : minusMap β k hk q = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrArg (QuotientAddGroup.mk' (N β γ'))
    (Subtype.ext (Prod.ext (e t.1.1) (AddMonoidHom.ext fun z => e (t.1.2 z))))

theorem Iso.plus (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y} (hi : Iso α γ) :
    Iso (plusAct β δ α) (plusAct β δ γ) := by
  obtain ⟨e, he⟩ := hi
  have hs := Equi.symm e he
  refine Exists.intro
    { toFun := plusMap β δ e.toAddMonoidHom he
      invFun := plusMap β δ e.symm.toAddMonoidHom hs
      left_inv := fun p => Subtype.ext (Prod.ext (e.symm_apply_apply _)
        (AddMonoidHom.ext fun z => e.symm_apply_apply _))
      right_inv := fun p => Subtype.ext (Prod.ext (e.apply_symm_apply _)
        (AddMonoidHom.ext fun z => e.apply_symm_apply _))
      map_add' := map_add _ }
    ⟨fun c p => (plusMap_equi β δ _ he).d c p, fun z p => (plusMap_equi β δ _ he).a z p⟩

theorem Iso.minus (β : Bip lam rho) (δ : Dual rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'}
    (hi : Iso α' γ') : Iso (minusAct β δ α') (minusAct β δ γ') := by
  obtain ⟨e, he⟩ := hi
  have hs := Equi.symm e he
  refine Exists.intro
    { toFun := minusMap β e.toAddMonoidHom he
      invFun := minusMap β e.symm.toAddMonoidHom hs
      left_inv := fun q => ((minusMap_comp' β he hs (Equi.id α') (fun x => (e.symm_apply_apply x).symm) q).symm.trans
        (minusMap_id' β (Equi.id α') (fun _ => rfl) q))
      right_inv := fun q => ((minusMap_comp' β hs he (Equi.id γ') (fun x => (e.apply_symm_apply x).symm) q).symm.trans
        (minusMap_id' β (Equi.id γ') (fun _ => rfl) q))
      map_add' := map_add _ }
    ⟨fun c p => (minusMap_equi β δ _ he).d c p, fun z p => (minusMap_equi β δ _ he).a z p⟩

/-- Naturality of the first comparison map. -/
theorem psi_nat (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {γ : Act lam rho Y}
    (hα : Onto β δ α) (hγ : Onto β δ γ) (h : X →+ Y) (hh : Equi α γ h) (q : Minus β (plusAct β δ α)) :
    h (psi (reflPlus β δ α hα) q) =
      psi (reflPlus β δ γ hγ) (minusMap β (plusMap β δ h hh) (plusMap_equi β δ h hh) q) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  show h (t.1.1.1.1 + ∑ i, α.a (δ.u i) ((t.1.2 (δ.v i)).1.1)) =
    h t.1.1.1.1 + ∑ i, γ.a (δ.u i) (h ((t.1.2 (δ.v i)).1.1))
  rw [map_add, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => hh.a _ _)

theorem pM'_nat (β : Bip lam rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'} (h : X' →+ Y')
    (hh : Equi α' γ' h) (y : X') : pM' β γ' (h y) = minusMap β h hh (pM' β α' y) :=
  congrArg (QuotientAddGroup.mk' (N β γ'))
    (Subtype.ext (Prod.ext (hh.d _ _).symm (AddMonoidHom.comp_zero h).symm))

/-- Naturality of the second comparison map. -/
theorem theta_nat (β : Bip lam rho) (δ : Dual rho) {α' : Act rho lam X'} {γ' : Act rho lam Y'}
    (hα : Into β α') (hγ : Into β γ') (h : X' →+ Y') (hh : Equi α' γ' h) (y : X') :
    theta (reflMinus β δ γ' hγ) (h y) =
      plusMap β δ (minusMap β h hh) (minusMap_equi β δ h hh) (theta (reflMinus β δ α' hα) y) := by
  refine Subtype.ext (Prod.ext (pM'_nat β h hh y) (AddMonoidHom.ext fun z => ?_))
  show pM' β γ' (γ'.a z (h y)) = minusMap β h hh (pM' β α' (α'.a z y))
  rw [← hh.a]
  exact pM'_nat β h hh _

/-! ## Stage 3: indecomposable actions and their transport along both reflections -/

/-- A nonzero action whose equivariant idempotent endomorphisms are zero or the identity. -/
def Indec (α : Act lam rho X) : Prop :=
  (∃ x : X, x ≠ 0) ∧ ∀ e : X →+ X, Equi α α e → (∀ x, e (e x) = e x) → (∀ x, e x = 0) ∨ (∀ x, e x = x)

theorem Indec.iso {α : Act lam rho X} {γ : Act lam rho Y} (e : X ≃+ Y) (he : Equi α γ e.toAddMonoidHom)
    (hi : Indec α) : Indec γ := by
  obtain ⟨⟨x, hx⟩, hI⟩ := hi
  refine ⟨⟨e x, fun h0 => hx (e.injective (h0.trans (map_zero e).symm))⟩, fun k hk hkk => ?_⟩
  have hs := Equi.symm e he
  have hk' : Equi α α (e.symm.toAddMonoidHom.comp (k.comp e.toAddMonoidHom)) := (he.comp hk).comp hs
  rcases hI _ hk' (fun x => by
    show e.symm (k (e (e.symm (k (e x))))) = e.symm (k (e x))
    rw [e.apply_symm_apply, hkk]) with h0 | h1
  · left
    intro y
    have h2 : e.symm (k (e (e.symm y))) = 0 := h0 (e.symm y)
    rw [e.apply_symm_apply] at h2
    exact e.symm.injective (h2.trans (map_zero e.symm).symm)
  · right
    intro y
    have h2 : e.symm (k (e (e.symm y))) = e.symm y := h1 (e.symm y)
    rw [e.apply_symm_apply] at h2
    exact e.symm.injective h2

theorem Indec.of_iso {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) (hi : Indec α) : Indec γ := by
  obtain ⟨e, he⟩ := h
  exact Indec.iso e he hi

/-- The source reflection of an indecomposable of the into class is indecomposable. -/
theorem indec_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') (hi : Indec α') :
    Indec (minusAct β δ α') := by
  have hP : Indec (plusAct β δ (minusAct β δ α')) :=
    Indec.iso (AddEquiv.ofBijective (theta (reflMinus β δ α' h)) ⟨theta_injective _, theta_surjective _⟩)
      ⟨fun c y => theta_d _ c y, fun z y => theta_a _ z y⟩ hi
  have hon : Onto β δ (minusAct β δ α') := (reflMinus β δ α' h).onto
  obtain ⟨⟨y, hy⟩, _⟩ := hi
  refine ⟨?_, fun e he hee => ?_⟩
  · by_contra hall
    have h0 : ∀ m : Minus β α', m = 0 := fun m => by_contra fun hm => hall ⟨m, hm⟩
    apply hy
    apply theta_injective (reflMinus β δ α' h)
    rw [map_zero]
    exact Subtype.ext (Prod.ext (h0 _) (AddMonoidHom.ext fun z => h0 _))
  · rcases hP.2 (plusMap β δ e he) (plusMap_equi β δ e he)
      (fun p => (plusMap_comp' β δ he he he (fun x => (hee x).symm) p).symm) with h0 | h1
    · left
      intro x
      obtain ⟨q, rfl⟩ := psi_surjective (reflPlus β δ (minusAct β δ α') hon) x
      rw [psi_nat β δ hon hon e he q, minusMap_zero' β (plusMap_equi β δ e he) h0 q, map_zero]
    · right
      intro x
      obtain ⟨q, rfl⟩ := psi_surjective (reflPlus β δ (minusAct β δ α') hon) x
      rw [psi_nat β δ hon hon e he q, minusMap_id' β (plusMap_equi β δ e he) h1 q]

/-- The sink reflection of an indecomposable of the onto class is indecomposable. -/
theorem indec_plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (h : Onto β δ α) (hi : Indec α) :
    Indec (plusAct β δ α) := by
  have hψ : Equi (minusAct β δ (plusAct β δ α)) α
      (AddEquiv.ofBijective (psi (reflPlus β δ α h)) ⟨psi_injective _, psi_surjective _⟩).toAddMonoidHom :=
    ⟨fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩
  have hM : Indec (minusAct β δ (plusAct β δ α)) := Indec.iso _ (Equi.symm _ hψ) hi
  have hin : Into β (plusAct β δ α) := plus_into β δ α
  obtain ⟨⟨x, hx⟩, _⟩ := hi
  refine ⟨?_, fun e he hee => ?_⟩
  · by_contra hall
    have h0 : ∀ p : Plus β δ α, p = 0 := fun p => by_contra fun hp => hall ⟨p, hp⟩
    obtain ⟨q, hq⟩ := psi_surjective (reflPlus β δ α h) x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    have ht : t = 0 := Subtype.ext (Prod.ext (h0 _) (AddMonoidHom.ext fun z => h0 _))
    rw [ht] at hq
    exact hx (hq.symm.trans (map_zero (psi (reflPlus β δ α h))))
  · rcases hM.2 (minusMap β e he) (minusMap_equi β δ e he)
      (fun q => (minusMap_comp' β he he he (fun x => (hee x).symm) q).symm) with h0 | h1
    · left
      intro y
      apply theta_injective (reflMinus β δ (plusAct β δ α) hin)
      exact ((theta_nat β δ hin hin e he y).trans
        (plusMap_zero' β δ (minusMap_equi β δ e he) h0 (theta (reflMinus β δ (plusAct β δ α) hin) y))).trans
        (map_zero (theta (reflMinus β δ (plusAct β δ α) hin))).symm
    · right
      intro y
      apply theta_injective (reflMinus β δ (plusAct β δ α) hin)
      exact (theta_nat β δ hin hin e he y).trans
        (plusMap_id' β δ (minusMap_equi β δ e he) h1 (theta (reflMinus β δ (plusAct β δ α) hin) y))

/-! ## Stage 4: rigidity (every self-extension splits) and its transport along the source reflection -/

variable {E : Type} [AddCommGroup E]

/-- Every extension of the action by itself splits. -/
def Rigid (α : Act lam rho X) : Prop :=
  ∀ (E : Type) [AddCommGroup E] (ε : Act lam rho E) (f : X →+ E) (g : E →+ X),
    Equi α ε f → Equi ε α g → Function.Injective f → Function.Surjective g →
    (∀ y, g y = 0 ↔ ∃ x, f x = y) → ∃ s : X →+ E, Equi α ε s ∧ ∀ x, g (s x) = x

theorem Rigid.iso {α : Act lam rho X} {γ : Act lam rho Y} (e : X ≃+ Y) (he : Equi α γ e.toAddMonoidHom)
    (hr : Rigid α) : Rigid γ := by
  intro E _ ε f g hf hg fi gs ex
  have hs := Equi.symm e he
  have hex : ∀ y, (e.symm.toAddMonoidHom.comp g) y = 0 ↔ ∃ x, (f.comp e.toAddMonoidHom) x = y := by
    intro y
    constructor
    · intro h0
      have h1 : g y = 0 := e.symm.injective (h0.trans (map_zero e.symm).symm)
      obtain ⟨x, hx⟩ := (ex y).1 h1
      refine ⟨e.symm x, ?_⟩
      show f (e (e.symm x)) = y
      rw [e.apply_symm_apply, hx]
    · rintro ⟨x, rfl⟩
      show e.symm (g (f (e x))) = 0
      rw [(ex _).2 ⟨e x, rfl⟩, map_zero]
  obtain ⟨s, hs', hgs⟩ := hr E ε (f.comp e.toAddMonoidHom) (e.symm.toAddMonoidHom.comp g) (he.comp hf)
    (hg.comp hs) (fi.comp e.injective) (e.symm.surjective.comp gs) hex
  refine ⟨s.comp e.symm.toAddMonoidHom, hs.comp hs', fun y => ?_⟩
  have h2 : e.symm (g (s (e.symm y))) = e.symm y := hgs (e.symm y)
  exact e.symm.injective h2

theorem Rigid.of_iso {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) (hr : Rigid α) : Rigid γ := by
  obtain ⟨e, he⟩ := h
  exact Rigid.iso e he hr

/-- Lifting of source-side linear maps out of `A` along a surjection (the dual basis makes `A` free enough). -/
theorem lift_lin (δ : Dual rho) {ε : Act lam rho E} {γ : Act lam rho Y} (g : E →+ Y) (hg : Equi ε γ g)
    (gs : Function.Surjective g) (φ : A →+ Y) (hφ : ∀ c z, φ (rho c * z) = γ.d c (φ z)) :
    ∃ ψ : A →+ E, (∀ c z, ψ (rho c * z) = ε.d c (ψ z)) ∧ ∀ z, g (ψ z) = φ z := by
  choose e he using fun i => gs (φ (δ.u i))
  refine ⟨AddMonoidHom.mk' (fun z => ∑ i, ε.d (δ.l (z * δ.v i)) (e i)) (fun z z' => by
    simp only [add_mul, map_add, ε.d_addl, Finset.sum_add_distrib]), fun c z => ?_, fun z => ?_⟩
  · show ∑ i, ε.d (δ.l (rho c * z * δ.v i)) (e i) = ε.d c (∑ i, ε.d (δ.l (z * δ.v i)) (e i))
    rw [ε.d_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, δ.lin, ε.d_mul]
  · show g (∑ i, ε.d (δ.l (z * δ.v i)) (e i)) = φ z
    rw [map_sum]
    have e1 : ∀ i, g (ε.d (δ.l (z * δ.v i)) (e i)) = φ (rho (δ.l (z * δ.v i)) * δ.u i) := fun i => by
      rw [hg.d, he, hφ]
    simp only [e1]
    rw [← map_sum, δ.exp1]

/-- The onto class is closed under extensions. -/
theorem onto_ext (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E} {γ : Act lam rho Y}
    (f : X →+ E) (g : E →+ Y) (hf : Equi α ε f) (hg : Equi ε γ g) (fi : Function.Injective f)
    (gs : Function.Surjective g) (ex : ∀ y, g y = 0 ↔ ∃ x, f x = y) (hα : Onto β δ α) (hγ : Onto β δ γ) :
    Onto β δ ε := by
  intro y hy
  have hgy : γ.d β.w (g y) = 0 := by rw [← hg.d, hy, map_zero]
  obtain ⟨φ2, hφ2, hs2⟩ := hγ (g y) hgy
  obtain ⟨φ, hφ, hgφ⟩ := lift_lin δ g hg gs φ2 hφ2
  have hk : g (y - ∑ i, ε.a (δ.u i) (φ (δ.v i))) = 0 := by
    rw [map_sub, map_sum]
    simp only [hg.a, hgφ]
    rw [hs2, sub_self]
  obtain ⟨x, hx⟩ := (ex _).1 hk
  have e0 : ∀ i, ε.d β.w (ε.a (δ.u i) (φ (δ.v i))) = 0 := fun i => by
    rw [← ε.tgt, β.hl, zero_mul, ε.a_zerol]
  have hwx : α.d β.w x = 0 := by
    apply fi
    rw [hf.d, hx, map_zero, ε.d_sub, hy, ε.d_sum]
    simp only [e0, Finset.sum_const_zero, sub_zero]
  obtain ⟨ψ, hψ, hsψ⟩ := hα x hwx
  refine ⟨φ + f.comp ψ, fun c z => ?_, ?_⟩
  · show φ (rho c * z) + f (ψ (rho c * z)) = ε.d c (φ z + f (ψ z))
    rw [hφ, hψ, hf.d, ε.d_add]
  · show ∑ i, ε.a (δ.u i) (φ (δ.v i) + f (ψ (δ.v i))) = y
    have e1 : ∀ i, ε.a (δ.u i) (φ (δ.v i) + f (ψ (δ.v i))) =
        ε.a (δ.u i) (φ (δ.v i)) + f (α.a (δ.u i) (ψ (δ.v i))) := fun i => by
      rw [hf.a, ε.a_add]
    simp only [e1, Finset.sum_add_distrib]
    rw [← map_sum, hsψ, hx]
    abel

theorem plusMap_inj (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E} (f : X →+ E)
    (hf : Equi α ε f) (fi : Function.Injective f) : Function.Injective (plusMap β δ f hf) := by
  intro p q hpq
  have h1 : f p.1.1 = f q.1.1 := congrArg (fun r : Plus β δ ε => r.1.1) hpq
  have h2 : ∀ z, f (p.1.2 z) = f (q.1.2 z) := fun z => congrArg (fun r : Plus β δ ε => r.1.2 z) hpq
  exact Subtype.ext (Prod.ext (fi h1) (AddMonoidHom.ext fun z => fi (h2 z)))

/-- The sink reflection is right exact on the onto class. -/
theorem plusMap_surj (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E}
    {γ : Act lam rho Y} (f : X →+ E) (g : E →+ Y) (hf : Equi α ε f) (hg : Equi ε γ g)
    (fi : Function.Injective f) (gs : Function.Surjective g) (ex : ∀ y, g y = 0 ↔ ∃ x, f x = y)
    (hα : Onto β δ α) : Function.Surjective (plusMap β δ g hg) := by
  intro p
  obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
  obtain ⟨y, hy⟩ := gs p.1.1
  obtain ⟨φ, hφ, hgφ⟩ := lift_lin δ g hg gs p.1.2 h2
  have hk : g (∑ i, ε.a (δ.u i) (φ (δ.v i))) = 0 := by
    rw [map_sum]
    simp only [hg.a, hgφ]
    exact h3
  obtain ⟨x, hx⟩ := (ex _).1 hk
  have hwx : α.d β.w x = 0 := by
    apply fi
    rw [hf.d, hx, map_zero, ε.d_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← ε.tgt, β.hl, zero_mul, ε.a_zerol]
  obtain ⟨ψ, hψ, hsψ⟩ := hα x hwx
  refine ⟨⟨(ε.d β.w y, φ - f.comp ψ), mem_Plus.2 ⟨?_, fun c z => ?_, ?_⟩⟩, ?_⟩
  · show ε.d β.w (ε.d β.w y) = ε.d β.w y
    rw [← ε.d_mul, β.idem]
  · show φ (rho c * z) - f (ψ (rho c * z)) = ε.d c (φ z - f (ψ z))
    rw [hφ, hψ, hf.d, ε.d_sub]
  · show ∑ i, ε.a (δ.u i) (φ (δ.v i) - f (ψ (δ.v i))) = 0
    have e1 : ∀ i, ε.a (δ.u i) (φ (δ.v i) - f (ψ (δ.v i))) =
        ε.a (δ.u i) (φ (δ.v i)) - f (α.a (δ.u i) (ψ (δ.v i))) := fun i => by
      rw [hf.a]
      exact map_sub (ε.aHom (δ.u i)) _ _
    simp only [e1, Finset.sum_sub_distrib]
    rw [← map_sum, hsψ, hx, sub_self]
  · refine Subtype.ext (Prod.ext ?_ (AddMonoidHom.ext fun z => ?_))
    · show g (ε.d β.w y) = p.1.1
      rw [hg.d, hy, h1]
    · show g (φ z - f (ψ z)) = p.1.2 z
      rw [map_sub, hgφ, (ex _).2 ⟨ψ z, rfl⟩, sub_zero]

/-- The sink reflection is exact in the middle. -/
theorem plusMap_exact (β : Bip lam rho) (δ : Dual rho) {α : Act lam rho X} {ε : Act lam rho E}
    {γ : Act lam rho Y} (f : X →+ E) (g : E →+ Y) (hf : Equi α ε f) (hg : Equi ε γ g)
    (fi : Function.Injective f) (ex : ∀ y, g y = 0 ↔ ∃ x, f x = y) (p : Plus β δ ε) :
    plusMap β δ g hg p = 0 ↔ ∃ q, plusMap β δ f hf q = p := by
  constructor
  · intro h0
    have h01 : g p.1.1 = 0 := congrArg (fun q : Plus β δ γ => q.1.1) h0
    have h02 : ∀ z, g (p.1.2 z) = 0 := fun z => congrArg (fun q : Plus β δ γ => q.1.2 z) h0
    obtain ⟨h1, h2, h3⟩ := mem_Plus.1 p.2
    obtain ⟨x, hx⟩ := (ex _).1 h01
    choose φ hφ using fun z => (ex _).1 (h02 z)
    refine ⟨⟨(x, AddMonoidHom.mk' φ (fun z z' => fi (by rw [map_add, hφ, hφ, hφ, map_add]))),
      mem_Plus.2 ⟨?_, fun c z => ?_, ?_⟩⟩, ?_⟩
    · show α.d β.w x = x
      apply fi
      rw [hf.d, hx, h1]
    · show φ (rho c * z) = α.d c (φ z)
      apply fi
      rw [hf.d, hφ, hφ, h2]
    · show ∑ i, α.a (δ.u i) (φ (δ.v i)) = 0
      apply fi
      rw [map_sum, map_zero]
      simp only [hf.a, hφ]
      exact h3
    · exact Subtype.ext (Prod.ext hx (AddMonoidHom.ext fun z => hφ z))
  · rintro ⟨q, rfl⟩
    exact Subtype.ext (Prod.ext ((ex _).2 ⟨q.1.1, rfl⟩) (AddMonoidHom.ext fun z => (ex _).2 ⟨q.1.2 z, rfl⟩))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- The source reflection of a rigid action of the into class is rigid. -/
theorem rigid_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') (hr : Rigid α') :
    Rigid (minusAct β δ α') := by
  have hon : Onto β δ (minusAct β δ α') := (reflMinus β δ α' h).onto
  have hP : Rigid (plusAct β δ (minusAct β δ α')) :=
    Rigid.iso (AddEquiv.ofBijective (theta (reflMinus β δ α' h)) ⟨theta_injective _, theta_surjective _⟩)
      ⟨fun c y => theta_d _ c y, fun z y => theta_a _ z y⟩ hr
  intro E _ ε f g hf hg fi gs ex
  have hE : Onto β δ ε := onto_ext β δ f g hf hg fi gs ex hon hon
  obtain ⟨s, hs, hgs⟩ := hP (Plus β δ ε) (plusAct β δ ε) (plusMap β δ f hf) (plusMap β δ g hg)
    (plusMap_equi β δ f hf) (plusMap_equi β δ g hg) (plusMap_inj β δ f hf fi)
    (plusMap_surj β δ f g hf hg fi gs ex hon) (plusMap_exact β δ f g hf hg fi ex)
  have hψX : Equi (minusAct β δ (plusAct β δ (minusAct β δ α'))) (minusAct β δ α')
      (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
        ⟨psi_injective _, psi_surjective _⟩).toAddMonoidHom :=
    ⟨fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩
  have hψXs := Equi.symm _ hψX
  have hψE : Equi (minusAct β δ (plusAct β δ ε)) ε (psi (reflPlus β δ ε hE)) :=
    ⟨fun c x => psi_d _ c x, fun z x => psi_a _ z x⟩
  refine ⟨(psi (reflPlus β δ ε hE)).comp ((minusMap β s hs).comp
    (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
      ⟨psi_injective _, psi_surjective _⟩).symm.toAddMonoidHom),
    (hψXs.comp (minusMap_equi β δ s hs)).comp hψE, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := psi_surjective (reflPlus β δ (minusAct β δ α') hon) x
  have e3 : (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
      ⟨psi_injective _, psi_surjective _⟩).symm (psi (reflPlus β δ (minusAct β δ α') hon) q) = q :=
    AddEquiv.symm_apply_apply (AddEquiv.ofBijective (psi (reflPlus β δ (minusAct β δ α') hon))
      ⟨psi_injective _, psi_surjective _⟩) q
  show g (psi (reflPlus β δ ε hE) (minusMap β s hs ((AddEquiv.ofBijective
    (psi (reflPlus β δ (minusAct β δ α') hon)) ⟨psi_injective _, psi_surjective _⟩).symm
      (psi (reflPlus β δ (minusAct β δ α') hon) q)))) = psi (reflPlus β δ (minusAct β δ α') hon) q
  rw [e3]
  have e0 := psi_nat β δ hE hon g hg (minusMap β s hs q)
  have e1 := minusMap_comp' β hs (plusMap_equi β δ g hg) (Equi.id (plusAct β δ (minusAct β δ α')))
    (fun p => (hgs p).symm) q
  have e2 := minusMap_id' β (Equi.id (plusAct β δ (minusAct β δ α'))) (fun _ => rfl) q
  exact e0.trans (congrArg (psi (reflPlus β δ (minusAct β δ α') hon)) (e1.symm.trans e2))

/-! ## Stage 5: the two split-offs (over a semisimple `D`) and the rigidity of the sink-supported actions -/

/-- The module structure over `D` of an action. -/
def Act.dMod (α : Act lam rho X) : Module D X where
  smul c x := α.d c x
  one_smul := α.d_one
  mul_smul := α.d_mul
  smul_zero := α.d_zero
  smul_add := α.d_add
  add_smul := α.d_addl
  zero_smul := α.d_zerol

/-- Over a semisimple `D` every `D`-stable subgroup is the image of a `D`-linear idempotent. -/
theorem exists_proj [IsSemisimpleRing D] (α : Act lam rho X) (I : AddSubgroup X)
    (hI : ∀ c x, x ∈ I → α.d c x ∈ I) :
    ∃ π : X →+ X, (∀ c x, π (α.d c x) = α.d c (π x)) ∧ (∀ x, π x ∈ I) ∧ (∀ x, x ∈ I → π x = x) := by
  letI : Module D X := α.dMod
  let I' : Submodule D X :=
    { carrier := I
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun c x hx => hI c x hx }
  obtain ⟨Q, hQ⟩ := exists_isCompl I'
  refine ⟨(I'.subtype.comp (Submodule.linearProjOfIsCompl I' Q hQ)).toAddMonoidHom,
    fun c x => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact map_smul (I'.subtype.comp (Submodule.linearProjOfIsCompl I' Q hQ)) c x
  · exact (Submodule.linearProjOfIsCompl I' Q hQ x).2
  · exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hQ (⟨x, hx⟩ : I'))

/-- The image of the collected incoming map. -/
def Img (δ : Dual rho) (α : Act lam rho X) : AddSubgroup X where
  carrier := {x | ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧ ∑ i, α.a (δ.u i) (g (δ.v i)) = x}
  zero_mem' := ⟨0, fun c _ => (α.d_zero c).symm, Finset.sum_eq_zero fun _ _ => α.a_zero _⟩
  add_mem' := by
    rintro x y ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    refine ⟨g + g', fun c z => ?_, ?_⟩
    · show g (rho c * z) + g' (rho c * z) = α.d c (g z + g' z)
      rw [hg, hg', α.d_add]
    · show ∑ i, α.a (δ.u i) (g (δ.v i) + g' (δ.v i)) =
        ∑ i, α.a (δ.u i) (g (δ.v i)) + ∑ i, α.a (δ.u i) (g' (δ.v i))
      simp only [α.a_add, Finset.sum_add_distrib]
  neg_mem' := by
    rintro x ⟨g, hg, rfl⟩
    refine ⟨-g, fun c z => ?_, ?_⟩
    · show -(g (rho c * z)) = α.d c (-(g z))
      rw [hg, α.d_neg]
    · show ∑ i, α.a (δ.u i) (-(g (δ.v i))) = -∑ i, α.a (δ.u i) (g (δ.v i))
      simp only [α.a_neg, Finset.sum_neg_distrib]

theorem mem_Img {δ : Dual rho} {α : Act lam rho X} {x : X} :
    x ∈ Img δ α ↔ ∃ g : A →+ X, (∀ c z, g (rho c * z) = α.d c (g z)) ∧
      ∑ i, α.a (δ.u i) (g (δ.v i)) = x := Iff.rfl

theorem Img_d (δ : Dual rho) (α : Act lam rho X) (c : D) (x : X) (hx : x ∈ Img δ α) : α.d c x ∈ Img δ α := by
  obtain ⟨g, hg, rfl⟩ := mem_Img.1 hx
  refine mem_Img.2 ⟨g.comp (AddMonoidHom.mulLeft (lam c)), fun c' z => ?_, ?_⟩
  · show g (lam c * (rho c' * z)) = α.d c' (g (lam c * z))
    rw [← hg, mul_left_comm]
  · show ∑ i, α.a (δ.u i) (g (lam c * δ.v i)) = α.d c (∑ i, α.a (δ.u i) (g (δ.v i)))
    rw [cas_inv δ α g hg (lam c), α.d_sum]
    exact Finset.sum_congr rfl fun i _ => α.tgt _ _ _

theorem a_mem_Img (δ : Dual rho) (α : Act lam rho X) (z : A) (x : X) : α.a z x ∈ Img δ α := by
  refine mem_Img.2 ⟨(α.dHomL x).comp (δ.l.comp (AddMonoidHom.mulLeft z)), fun c z' => ?_, ?_⟩
  · show α.d (δ.l (z * (rho c * z'))) x = α.d c (α.d (δ.l (z * z')) x)
    rw [mul_left_comm, δ.lin, α.d_mul]
  · show ∑ i, α.a (δ.u i) (α.d (δ.l (z * δ.v i)) x) = α.a z x
    have e1 : ∀ i, α.a (δ.u i) (α.d (δ.l (z * δ.v i)) x) = α.a (rho (δ.l (z * δ.v i)) * δ.u i) x :=
      fun i => (α.src _ _ _).symm
    simp only [e1]
    rw [← α.a_suml, δ.exp1]

/-- Split-off at the sinks: an indecomposable outside the onto class is supported on the sinks, with zero arrows. -/
theorem split_sink [IsSemisimpleRing D] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (hi : Indec α)
    (hn : ¬ Onto β δ α) : (∀ x, α.d β.w x = 0) ∧ (∀ z x, α.a z x = 0) := by
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj α (Img δ α) (Img_d δ α)
  have hw0 : ∀ z x, α.d β.w (α.a z x) = 0 := fun z x => by rw [← α.tgt, β.hl, zero_mul, α.a_zerol]
  have haw : ∀ z x, α.a z (α.d β.w x) = α.a z x := fun z x => by rw [← α.src, β.hr, one_mul]
  have hI0 : ∀ y, y ∈ Img δ α → α.d β.w y = 0 := by
    intro y hy
    obtain ⟨g, _, rfl⟩ := mem_Img.1 hy
    rw [α.d_sum]
    exact Finset.sum_eq_zero fun i _ => hw0 _ _
  have hπ0 : ∀ y, α.d β.w (π y) = 0 := fun y => hI0 _ (hπ2 y)
  have haπ : ∀ z y, α.a z (π y) = 0 := fun z y => by rw [← haw, hπ0, α.a_zero]
  have hww : ∀ x, α.d β.w (α.d β.w x) = α.d β.w x := fun x => by rw [← α.d_mul, β.idem]
  have hcomm : ∀ c x, α.d β.w (α.d c x) = α.d c (α.d β.w x) := fun c x => by
    rw [← α.d_mul, mul_comm, α.d_mul]
  have hd : ∀ x, α.d β.w (α.d β.w x + π (x - α.d β.w x)) = α.d β.w x := fun x => by
    rw [α.d_add, hww, hπ0, add_zero]
  have he : Equi α α (α.dHom β.w + π.comp (AddMonoidHom.id X - α.dHom β.w)) := by
    refine ⟨fun c x => ?_, fun z x => ?_⟩
    · show α.d β.w (α.d c x) + π (α.d c x - α.d β.w (α.d c x)) =
        α.d c (α.d β.w x + π (x - α.d β.w x))
      rw [hcomm c x, ← α.d_sub, hπ1, α.d_add]
    · show α.d β.w (α.a z x) + π (α.a z x - α.d β.w (α.a z x)) =
        α.a z (α.d β.w x + π (x - α.d β.w x))
      rw [hw0, zero_add, sub_zero, hπ3 _ (a_mem_Img δ α z x), α.a_add, haw, haπ, add_zero]
  rcases hi.2 _ he (fun x => by
    show α.d β.w (α.d β.w x + π (x - α.d β.w x)) +
      π (α.d β.w x + π (x - α.d β.w x) - α.d β.w (α.d β.w x + π (x - α.d β.w x))) =
        α.d β.w x + π (x - α.d β.w x)
    rw [hd, add_sub_cancel_left, hπ3 _ (hπ2 _)]) with h0 | h1
  · have hz : ∀ x, α.d β.w x = 0 := fun x => by
      have h2 : α.d β.w x + π (x - α.d β.w x) = 0 := h0 x
      rw [← hd x, h2, α.d_zero]
    exact ⟨hz, fun z x => by rw [← haw, hz, α.a_zero]⟩
  · refine (hn fun x hx => ?_).elim
    have h2 : α.d β.w x + π (x - α.d β.w x) = x := h1 x
    rw [hx, zero_add, sub_zero] at h2
    have h3 : x ∈ Img δ α := h2 ▸ hπ2 x
    exact mem_Img.1 h3

/-- The part killed by the idempotent and by all arrows. -/
def Ker (β : Bip lam rho) (α' : Act rho lam X') : AddSubgroup X' where
  carrier := {y | α'.d β.w y = 0 ∧ ∀ z, α'.a z y = 0}
  zero_mem' := ⟨α'.d_zero _, fun z => α'.a_zero z⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, fun z => ?_⟩
    · show α'.d β.w (x + y) = 0
      rw [α'.d_add, hx1, hy1, add_zero]
    · show α'.a z (x + y) = 0
      rw [α'.a_add, hx2, hy2, add_zero]
  neg_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, fun z => ?_⟩
    · show α'.d β.w (-x) = 0
      rw [α'.d_neg, hx1, neg_zero]
    · show α'.a z (-x) = 0
      rw [α'.a_neg, hx2, neg_zero]

theorem mem_Ker {β : Bip lam rho} {α' : Act rho lam X'} {y : X'} :
    y ∈ Ker β α' ↔ (α'.d β.w y = 0 ∧ ∀ z, α'.a z y = 0) := Iff.rfl

/-- Split-off at the sources: an indecomposable outside the into class is supported on the reflected part, with
zero arrows. -/
theorem split_source [IsSemisimpleRing D] (β : Bip lam rho) (α' : Act rho lam X') (hi : Indec α')
    (hn : ¬ Into β α') : (∀ y, α'.d β.w y = 0) ∧ (∀ z y, α'.a z y = 0) := by
  have hcomm : ∀ c x, α'.d β.w (α'.d c x) = α'.d c (α'.d β.w x) := fun c x => by
    rw [← α'.d_mul, mul_comm, α'.d_mul]
  have hK : ∀ c y, y ∈ Ker β α' → α'.d c y ∈ Ker β α' := by
    intro c y hy
    obtain ⟨h1, h2⟩ := mem_Ker.1 hy
    refine mem_Ker.2 ⟨?_, fun z => ?_⟩
    · rw [hcomm, h1, α'.d_zero]
    · rw [← α'.src, h2]
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj α' (Ker β α') hK
  have hwa : ∀ z y, α'.d β.w (α'.a z y) = α'.a z y := fun z y => by rw [← α'.tgt, β.hr, one_mul]
  have he : Equi α' α' (π.comp (AddMonoidHom.id X' - α'.dHom β.w)) := by
    refine ⟨fun c y => ?_, fun z y => ?_⟩
    · show π (α'.d c y - α'.d β.w (α'.d c y)) = α'.d c (π (y - α'.d β.w y))
      rw [hcomm c y, ← α'.d_sub, hπ1]
    · show π (α'.a z y - α'.d β.w (α'.a z y)) = α'.a z (π (y - α'.d β.w y))
      rw [hwa, sub_self, map_zero, (mem_Ker.1 (hπ2 _)).2 z]
  rcases hi.2 _ he (fun y => by
    show π (π (y - α'.d β.w y) - α'.d β.w (π (y - α'.d β.w y))) = π (y - α'.d β.w y)
    rw [(mem_Ker.1 (hπ2 _)).1, sub_zero, hπ3 _ (hπ2 _)]) with h0 | h1
  · refine (hn fun y hy1 hy2 => ?_).elim
    have h2 : π (y - α'.d β.w y) = 0 := h0 y
    rw [hy1, sub_zero, hπ3 y (mem_Ker.2 ⟨hy1, hy2⟩)] at h2
    exact h2
  · have hall : ∀ y, y ∈ Ker β α' := fun y => by
      have h2 : π (y - α'.d β.w y) = y := h1 y
      exact h2 ▸ hπ2 _
    exact ⟨fun y => (mem_Ker.1 (hall y)).1, fun z y => (mem_Ker.1 (hall y)).2 z⟩

/-- Factoring an additive map through a surjection that kills at least as much. -/
theorem lift_surj {W : Type} [AddCommGroup W] (g : E →+ X) (gs : Function.Surjective g) (q : E →+ W)
    (hq : ∀ y, g y = 0 → q y = 0) : ∃ s : X →+ W, ∀ y, s (g y) = q y := by
  choose r hr using gs
  refine ⟨AddMonoidHom.mk' (fun x => q (r x)) (fun x x' => ?_), fun y => ?_⟩
  · have h1 : q (r (x + x') - (r x + r x')) = 0 := hq _ (by rw [map_sub, map_add, hr, hr, hr, sub_self])
    rw [map_sub, map_add, sub_eq_zero] at h1
    exact h1
  · show q (r (g y)) = q y
    have h1 : q (r (g y) - y) = 0 := hq _ (by rw [map_sub, hr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1

/-- An action supported on the sinks is rigid (over a semisimple `D`). -/
theorem rigid_sink [IsSemisimpleRing D] (β : Bip lam rho) (α : Act lam rho X) (h1 : ∀ x, α.d β.w x = 0) :
    Rigid α := by
  intro E _ ε f g hf hg fi gs ex
  have hE1 : ∀ y, ε.d β.w y = 0 := by
    intro y
    have h2 : g (ε.d β.w y) = 0 := by rw [hg.d, h1]
    obtain ⟨x, hx⟩ := (ex _).1 h2
    have h3 : ε.d β.w (ε.d β.w y) = ε.d β.w y := by rw [← ε.d_mul, β.idem]
    rw [← h3, ← hx, ← hf.d, h1, map_zero]
  have hEa : ∀ z y, ε.a z y = 0 := fun z y => by
    have h2 : ε.a z (ε.d β.w y) = ε.a z y := by rw [← ε.src, β.hr, one_mul]
    rw [← h2, hE1, ε.a_zero]
  have hXa : ∀ z x, α.a z x = 0 := fun z x => by
    have h2 : α.a z (α.d β.w x) = α.a z x := by rw [← α.src, β.hr, one_mul]
    rw [← h2, h1, α.a_zero]
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj ε f.range (by
    rintro c y ⟨x, rfl⟩
    exact ⟨α.d c x, hf.d c x⟩)
  obtain ⟨s, hs⟩ := lift_surj g gs (AddMonoidHom.id E - π) (fun y hy => by
    obtain ⟨x, hx⟩ := (ex _).1 hy
    show y - π y = 0
    rw [hπ3 y ⟨x, hx⟩, sub_self])
  refine ⟨s, ⟨fun c x => ?_, fun z x => ?_⟩, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := gs x
    rw [← hg.d, hs, hs]
    show ε.d c y - π (ε.d c y) = ε.d c (y - π y)
    rw [hπ1, ε.d_sub]
  · rw [hXa, map_zero, hEa]
  · obtain ⟨y, rfl⟩ := gs x
    rw [hs]
    show g (y - π y) = g y
    obtain ⟨x', hx'⟩ := hπ2 y
    rw [map_sub, ← hx', (ex _).2 ⟨x', rfl⟩, sub_zero]

end FAMIN

namespace FAMIN

/-- The colour idempotent of the reversed species: the complementary idempotent. -/
def Bip.swap {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} (β : Bip lam rho) : Bip rho lam where
  w := 1 - β.w
  idem := by
    have h : (1 - β.w) * (1 - β.w) = 1 - β.w - β.w + β.w * β.w := by ring
    rw [h, β.idem]
    ring
  hr := by rw [map_sub, map_one, β.hl, sub_zero]
  hl := by rw [map_sub, map_one, β.hr, sub_self]

/-- A finite product of fields is a semisimple ring. -/
theorem semisimple_pi {B : Type} [Finite B] (F : B → Type) [∀ i, Field (F i)] : IsSemisimpleRing (∀ i, F i) :=
  inferInstance

/-- The dual-basis datum of a finite field over a subfield: the trace form, a basis and its dual basis. -/
theorem field_dual (F L : Type) [Field F] [Field L] [Finite L] (φ : F →+* L) :
    ∃ (n : ℕ) (u v : Fin n → L) (l : L →+ F), (∀ c z, l (φ c * z) = c * l z) ∧
      (∀ z, ∑ i, φ (l (z * v i)) * u i = z) ∧ (∀ z, ∑ i, φ (l (u i * z)) * v i = z) := by
  letI : Algebra F L := φ.toAlgebra
  haveI : Finite F := Finite.of_injective φ φ.injective
  haveI : FiniteDimensional F L := Module.Finite.of_finite
  haveI : Algebra.IsSeparable F L := inferInstance
  have hB : (Algebra.traceForm F L).Nondegenerate := by
    first
      | exact traceForm_nondegenerate F L
      | exact Algebra.traceForm_nondegenerate F L
  let b : Module.Basis (Fin (Module.finrank F L)) F L := Module.finBasis F L
  let b' : Module.Basis (Fin (Module.finrank F L)) F L := (Algebra.traceForm F L).dualBasis hB b
  have hbb : (Algebra.traceForm F L).dualBasis hB b' = b :=
    LinearMap.BilinForm.dualBasis_dualBasis hB (Algebra.traceForm_isSymm F) b
  have hsm : ∀ (c : F) (z : L), φ c * z = c • z := fun c z => (Algebra.smul_def c z).symm
  refine ⟨Module.finrank F L, b', b, (Algebra.trace F L).toAddMonoidHom, ?_, ?_, ?_⟩
  · intro c z
    show Algebra.trace F L (φ c * z) = c * Algebra.trace F L z
    rw [hsm, map_smul, smul_eq_mul]
  · intro z
    have h := b'.sum_repr z
    have h2 : ∀ i, b'.repr z i = Algebra.trace F L (z * b i) := fun i => by
      rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
    calc ∑ i, φ ((Algebra.trace F L).toAddMonoidHom (z * b i)) * b' i
        = ∑ i, b'.repr z i • b' i := Finset.sum_congr rfl fun i _ => by
          rw [h2 i, ← hsm]
          rfl
      _ = z := h
  · intro z
    have h := b.sum_repr z
    have h2 : ∀ i, b.repr z i = Algebra.trace F L (b' i * z) := fun i => by
      have e1 : b.repr z i = ((Algebra.traceForm F L).dualBasis hB b').repr z i := by rw [hbb]
      rw [e1, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm]
    calc ∑ i, φ ((Algebra.trace F L).toAddMonoidHom (b' i * z)) * b i
        = ∑ i, b.repr z i • b i := Finset.sum_congr rfl fun i _ => by
          rw [h2 i, ← hsm]
          rfl
      _ = z := h

/-- The dual-basis datum of a finite product of finite field extensions, indexed by the edges. -/
theorem pi_dual {B E : Type} [Fintype E] [DecidableEq E] [DecidableEq B] (FD : B → Type) (FA : E → Type)
    [∀ i, Field (FD i)] [∀ e, Field (FA e)] [∀ e, Finite (FA e)] (s : E → B) (φ : ∀ e, FD (s e) →+* FA e)
    (rho : (∀ i, FD i) →+* (∀ e, FA e)) (hrho : ∀ c e, rho c e = φ e (c (s e))) : Nonempty (Dual rho) := by
  choose n u v l hlin h1 h2 using fun e => field_dual (FD (s e)) (FA e) (φ e)
  let eqv : (Σ e, Fin (n e)) ≃ Fin (Fintype.card (Σ e, Fin (n e))) := Fintype.equivFin _
  let L : (∀ e, FA e) →+ (∀ i, FD i) :=
    AddMonoidHom.mk' (fun z => ∑ e, Pi.single (s e) (l e (z e))) (by
      intro z z'
      simp only [Pi.add_apply, map_add, Pi.single_add, Finset.sum_add_distrib])
  have hLs : ∀ (z : ∀ e, FA e) (e : E) (y : FA e), L (z * Pi.single e y) = Pi.single (s e) (l e (z e * y)) := by
    intro z e y
    show ∑ e'', Pi.single (s e'') (l e'' ((z * Pi.single e y) e'')) = _
    rw [Finset.sum_eq_single e]
    · rw [Pi.mul_apply, Pi.single_eq_same]
    · intro e'' _ hne
      rw [Pi.mul_apply, Pi.single_eq_of_ne hne, mul_zero, map_zero, Pi.single_zero]
    · intro h
      exact absurd (Finset.mem_univ e) h
  have hrs : ∀ (e : E) (x : FD (s e)), rho (Pi.single (s e) x) e = φ e x := by
    intro e x
    rw [hrho, Pi.single_eq_same]
  have key : ∀ (z : ∀ e, FA e) (U V : ∀ e, Fin (n e) → FA e),
      (∀ e, ∑ i, φ e (l e (z e * V e i)) * U e i = z e) →
      ∑ i : Fin (Fintype.card (Σ e, Fin (n e))),
        rho (L (z * Pi.single (eqv.symm i).1 (V _ (eqv.symm i).2))) * Pi.single (eqv.symm i).1 (U _ (eqv.symm i).2)
          = z := by
    intro z U V hUV
    rw [Equiv.sum_comp eqv.symm (fun x : Σ e, Fin (n e) => rho (L (z * Pi.single x.1 (V _ x.2))) * Pi.single x.1 (U _ x.2)),
      Fintype.sum_sigma]
    funext e'
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · rw [Finset.sum_apply]
      rw [← hUV e']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.mul_apply, Pi.single_eq_same, hLs, hrs]
    · intro e _ hne
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ e') h
  refine ⟨⟨Fintype.card (Σ e, Fin (n e)), fun i => Pi.single (eqv.symm i).1 (u _ (eqv.symm i).2),
    fun i => Pi.single (eqv.symm i).1 (v _ (eqv.symm i).2), L, ?_, ?_, ?_⟩⟩
  · intro c z
    show ∑ e, Pi.single (s e) (l e ((rho c * z) e)) = c * ∑ e, Pi.single (s e) (l e (z e))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Pi.mul_apply, hrho, hlin]
    funext i
    by_cases h : i = s e
    · subst h
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  · intro z
    exact key z u v (fun e => h1 e (z e))
  · intro z
    have hk := key z v u (fun e => by
      have := h2 e (z e)
      simpa only [mul_comm (z e)] using this)
    simpa only [mul_comm z] using hk

end FAMIN

namespace FAMIN

/-- Two actions with the same two operations are equal. -/
theorem Act.ext' {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]
    {α γ : Act lam rho X} (hd : α.d = γ.d) (ha : α.a = γ.a) : α = γ := by
  cases α
  cases γ
  cases hd
  cases ha
  rfl

end FAMIN

namespace FAMIN

section simples
variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)]
  {A : Type} [CommRing A]

/-- Step B: the simple action at the vertex `j`: the field of the vertex, with zero arrows. -/
def simpleAct (lam rho : (∀ i, FD i) →+* A) (j : B) : Act lam rho (FD j) where
  d c x := c j * x
  a _ _ := 0
  d_add c x y := mul_add _ _ _
  d_addl c c' x := by
    show (c j + c' j) * x = c j * x + c' j * x
    exact add_mul _ _ _
  d_one x := by
    show (1 : FD j) * x = x
    exact one_mul x
  d_mul c c' x := by
    show (c j * c' j) * x = c j * (c' j * x)
    exact mul_assoc _ _ _
  a_add _ _ _ := (add_zero 0).symm
  a_addl _ _ _ := (add_zero 0).symm
  tgt c _ _ := (mul_zero _).symm
  src _ _ _ := rfl
  sq _ _ _ := rfl

theorem simpleAct_d (lam rho : (∀ i, FD i) →+* A) (j : B) (c : ∀ i, FD i) (x : FD j) :
    (simpleAct lam rho j).d c x = c j * x := rfl

/-- Step B: the vertex simple is indecomposable. -/
theorem simple_indec (lam rho : (∀ i, FD i) →+* A) (j : B) : Indec (simpleAct lam rho j) := by
  refine ⟨⟨(1 : FD j), one_ne_zero⟩, fun e he hee => ?_⟩
  have hlin : ∀ x : FD j, e x = x * e 1 := fun x => by
    have h2 : e ((Pi.single j x : ∀ i, FD i) j * 1) = (Pi.single j x : ∀ i, FD i) j * e 1 :=
      he.d (Pi.single j x) 1
    rw [Pi.single_eq_same, mul_one] at h2
    exact h2
  have h1 : e 1 * e 1 = e 1 := by
    have h := hee 1
    rw [hlin (e 1)] at h
    exact h
  have h0 : e 1 * (e 1 - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · left
    intro x
    rw [hlin x, h, mul_zero]
  · right
    intro x
    rw [hlin x, sub_eq_zero.1 h, mul_one]

/-- Step B: the vertex simple at a vertex where the colour idempotent vanishes (a sink) is rigid. -/
theorem simple_rigid [IsSemisimpleRing (∀ i, FD i)] {lam rho : (∀ i, FD i) →+* A} (β : Bip lam rho) (j : B)
    (hj : β.w j = 0) : Rigid (simpleAct lam rho j) :=
  rigid_sink β _ (fun x => by
    show β.w j * x = 0
    rw [hj, zero_mul])

/-- Step B: an indecomposable action with zero arrows is the simple action at one vertex `j`; every element of the
vertex algebra that acts by zero vanishes at `j`. -/
theorem simple_unique [IsSemisimpleRing (∀ i, FD i)] {lam rho : (∀ i, FD i) →+* A} {X : Type} [AddCommGroup X]
    (α : Act lam rho X) (hi : Indec α) (ha : ∀ z x, α.a z x = 0) :
    ∃ j, Iso (simpleAct lam rho j) α ∧ ∀ w : (∀ i, FD i), (∀ x, α.d w x = 0) → w j = 0 := by
  obtain ⟨⟨x, hx⟩, hI⟩ := hi
  have hsum : ∑ i, α.d (Pi.single i 1) x = x := by
    have h1 : (∑ i, (Pi.single i (1 : FD i) : ∀ i, FD i)) = 1 := Finset.univ_sum_single (1 : ∀ i, FD i)
    have h2 : α.d (∑ i, (Pi.single i (1 : FD i) : ∀ i, FD i)) x = ∑ i, α.d (Pi.single i 1) x :=
      map_sum (α.dHomL x) _ _
    rw [h1, α.d_one] at h2
    exact h2.symm
  obtain ⟨j, hj⟩ : ∃ j, α.d (Pi.single j 1) x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx (hsum.symm.trans (Finset.sum_eq_zero fun i _ => hcon i))
  have hsm : ∀ (c : ∀ i, FD i) (b : FD j), c * Pi.single j b = Pi.single j (c j * b) := by
    intro c b
    funext i
    by_cases h : i = j
    · subst h
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  let y : X := α.d (Pi.single j 1) x
  let φ : FD j →+ X := (α.dHomL y).comp (AddMonoidHom.single FD j)
  have hφ : ∀ b, φ b = α.d (Pi.single j b) y := fun _ => rfl
  have k1 : ∀ c b, α.d c (φ b) = φ (c j * b) := fun c b => by
    rw [hφ, hφ, ← α.d_mul, hsm]
  have k2 : φ 1 = y := by
    show α.d (Pi.single j 1) (α.d (Pi.single j 1) x) = α.d (Pi.single j 1) x
    rw [← α.d_mul, hsm, Pi.single_eq_same, mul_one]
  have inj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun b hb => ?_
    by_contra hb0
    have h3 : α.d (Pi.single j b⁻¹) (φ b) = y := by
      rw [k1, Pi.single_eq_same, inv_mul_cancel₀ hb0, k2]
    rw [hb, α.d_zero] at h3
    exact hj h3.symm
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj α (AddMonoidHom.range φ) (fun c x' hx' => by
    obtain ⟨b, rfl⟩ := hx'
    exact ⟨c j * b, (k1 c b).symm⟩)
  have surj : Function.Surjective φ := by
    rcases hI π ⟨hπ1, fun z x' => by rw [ha, map_zero, ha]⟩ (fun x' => hπ3 _ (hπ2 x')) with h | h
    · exfalso
      have h4 : π y = y := hπ3 y ⟨1, k2⟩
      exact hj ((h y).symm.trans h4).symm
    · intro x'
      have h5 := hπ2 x'
      rw [h x'] at h5
      exact h5
  refine ⟨j, ⟨AddEquiv.ofBijective φ ⟨inj, surj⟩, ⟨fun c b => (k1 c b).symm, fun z b => ?_⟩⟩, fun w hw => ?_⟩
  · show φ 0 = α.a z (φ b)
    rw [map_zero, ha]
  · have h6 : φ (w j * 1) = 0 := by rw [← k1, hw]
    have h7 := (injective_iff_map_eq_zero φ).1 inj _ h6
    rwa [mul_one] at h7

end simples
end FAMIN

namespace FAMIN

section dims
variable {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]
  {X' : Type} [AddCommGroup X']

/-- Step C: the sink reflection of a finite action is finite. -/
theorem finite_plus [Finite A] [Finite X] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) :
    Finite (Plus β δ α) := by
  haveI : Finite (A →+ X) := Finite.of_injective (fun g : A →+ X => (g : A → X)) DFunLike.coe_injective
  infer_instance

/-- Step C: the source reflection of a finite action is finite. -/
theorem finite_minus [Finite A] [Finite X'] (β : Bip lam rho) (α' : Act rho lam X') :
    Finite (Minus β α') := by
  haveI : Finite (A →+ X') := Finite.of_injective (fun g : A →+ X' => (g : A → X')) DFunLike.coe_injective
  haveI : Finite (T β α') := inferInstance
  exact Finite.of_surjective (QuotientAddGroup.mk' (N β α')) (QuotientAddGroup.mk'_surjective _)

/-- The part of an action fixed by an element of the vertex algebra (for a vertex idempotent: the vertex space). -/
def Act.node (α : Act lam rho X) (ε : D) : AddSubgroup X where
  carrier := {x | α.d ε x = x}
  zero_mem' := α.d_zero ε
  add_mem' := by
    intro x y (hx : α.d ε x = x) (hy : α.d ε y = y)
    show α.d ε (x + y) = x + y
    rw [α.d_add, hx, hy]
  neg_mem' := by
    intro x (hx : α.d ε x = x)
    show α.d ε (-x) = -x
    rw [α.d_neg, hx]

theorem Act.mem_node {α : Act lam rho X} {ε : D} {x : X} : x ∈ α.node ε ↔ α.d ε x = x := Iff.rfl

/-- The source-side linear maps out of the arrow bimodule that are supported at `ε` on the target side. -/
def Hsub (α : Act lam rho X) (ε : D) : AddSubgroup (A →+ X) where
  carrier := {g | (∀ c z, g (rho c * z) = α.d c (g z)) ∧ ∀ z, g (lam ε * z) = g z}
  zero_mem' := ⟨fun c _ => (α.d_zero c).symm, fun _ => rfl⟩
  add_mem' := by
    rintro g g' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun c z => ?_, fun z => ?_⟩
    · show g (rho c * z) + g' (rho c * z) = α.d c (g z + g' z)
      rw [α.d_add, h1, h1']
    · show g (lam ε * z) + g' (lam ε * z) = g z + g' z
      rw [h2, h2']
  neg_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨fun c z => ?_, fun z => ?_⟩
    · show -(g (rho c * z)) = α.d c (-(g z))
      rw [α.d_neg, h1]
    · show -(g (lam ε * z)) = -(g z)
      rw [h2]

theorem mem_Hsub {α : Act lam rho X} {ε : D} {g : A →+ X} :
    g ∈ Hsub α ε ↔ ((∀ c z, g (rho c * z) = α.d c (g z)) ∧ ∀ z, g (lam ε * z) = g z) := Iff.rfl

/-- The collected incoming map on the maps supported at `ε`. -/
def qmap (δ : Dual rho) (α : Act lam rho X) (ε : D) : Hsub α ε →+ X :=
  AddMonoidHom.mk' (fun g => ∑ i, α.a (δ.u i) (g.1 (δ.v i))) (by
    intro g g'
    show ∑ i, α.a (δ.u i) (g.1 (δ.v i) + g'.1 (δ.v i)) = _
    simp only [α.a_add, Finset.sum_add_distrib])

/-- Step C, the sink formula in counting form: for an action of the onto class and an idempotent `ε` of the vertex
algebra supported on the sinks, the `ε`-part of the sink reflection times the `ε`-part of the action has as many
elements as the group of source-side linear maps out of the arrow bimodule supported at `ε`. -/
theorem card_plus_sink [Finite A] [Finite X] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : Onto β δ α) (ε : D) (hε : ε * ε = ε) (hw : ε * β.w = 0) :
    Nat.card ((plusAct β δ α).node ε) * Nat.card (α.node ε) = Nat.card (Hsub α ε) := by
  haveI : Finite (A →+ X) := Finite.of_injective (fun g : A →+ X => (g : A → X)) DFunLike.coe_injective
  have hq : ∀ g : Hsub α ε, α.d ε (qmap δ α ε g) = qmap δ α ε g := by
    intro g
    obtain ⟨h1, h2⟩ := mem_Hsub.1 g.2
    show α.d ε (∑ i, α.a (δ.u i) (g.1 (δ.v i))) = ∑ i, α.a (δ.u i) (g.1 (δ.v i))
    rw [α.d_sum]
    have e1 : ∀ i, α.d ε (α.a (δ.u i) (g.1 (δ.v i))) = α.a (lam ε * δ.u i) (g.1 (δ.v i)) :=
      fun i => (α.tgt _ _ _).symm
    simp only [e1]
    rw [← cas_inv δ α g.1 h1 (lam ε)]
    simp only [h2]
  have hrange : (qmap δ α ε).range = α.node ε := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact hq g
    · intro (hx : α.d ε x = x)
      have hwx : α.d β.w x = 0 := by
        rw [← hx, ← α.d_mul, mul_comm, hw, α.d_zerol]
      obtain ⟨g0, hg0, hsum⟩ := h x hwx
      refine ⟨⟨g0.comp (AddMonoidHom.mulLeft (lam ε)), mem_Hsub.2 ⟨?_, ?_⟩⟩, ?_⟩
      · intro c z
        show g0 (lam ε * (rho c * z)) = α.d c (g0 (lam ε * z))
        rw [mul_left_comm, hg0]
      · intro z
        show g0 (lam ε * (lam ε * z)) = g0 (lam ε * z)
        rw [← mul_assoc, ← map_mul, hε]
      · show ∑ i, α.a (δ.u i) (g0 (lam ε * δ.v i)) = x
        rw [cas_inv δ α g0 hg0 (lam ε)]
        have e1 : ∀ i, α.a (lam ε * δ.u i) (g0 (δ.v i)) = α.d ε (α.a (δ.u i) (g0 (δ.v i))) :=
          fun i => α.tgt _ _ _
        simp only [e1]
        rw [← α.d_sum, hsum, hx]
  have hk : Nat.card (qmap δ α ε).ker = Nat.card ((plusAct β δ α).node ε) := by
    let F : (qmap δ α ε).ker → (plusAct β δ α).node ε := fun k =>
      ⟨⟨((0 : X), k.1.1), mem_Plus.2 ⟨α.d_zero _, (mem_Hsub.1 k.1.2).1, AddMonoidHom.mem_ker.1 k.2⟩⟩, by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact α.d_zero ε
        · exact AddMonoidHom.ext fun z => (mem_Hsub.1 k.1.2).2 z⟩
    refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
    · intro k k' hkk
      have h3 : k.1.1 = k'.1.1 := congrArg (fun p : (plusAct β δ α).node ε => p.1.1.2) hkk
      exact Subtype.ext (Subtype.ext h3)
    · intro p
      obtain ⟨hp1, hp2, hp3⟩ := mem_Plus.1 p.1.2
      have hpn : (plusAct β δ α).d ε p.1 = p.1 := p.2
      have hx0 : p.1.1.1 = 0 := by
        have h4 : α.d ε p.1.1.1 = p.1.1.1 := congrArg (fun q : Plus β δ α => q.1.1) hpn
        rw [← h4, ← hp1, ← α.d_mul, hw, α.d_zerol]
      have hg : ∀ z, p.1.1.2 (lam ε * z) = p.1.1.2 z := fun z =>
        congrArg (fun q : Plus β δ α => q.1.2 z) hpn
      refine ⟨⟨⟨p.1.1.2, mem_Hsub.2 ⟨hp2, hg⟩⟩, AddMonoidHom.mem_ker.2 hp3⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (Prod.ext hx0.symm rfl))
  have hc : Nat.card (qmap δ α ε).ker * Nat.card (qmap δ α ε).range = Nat.card (Hsub α ε) := by
    first
      | exact AddMonoidHom.card_ker_mul_card_range (qmap δ α ε)
      | (rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (qmap δ α ε).ker,
          Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (qmap δ α ε)).toEquiv, mul_comm])
  rw [← hc, hk, hrange]

/-- Step C, the unreflected colour: for an idempotent `ε` of the vertex algebra supported on the sources, the
`ε`-part of the sink reflection is the `ε`-part of the action. -/
theorem card_plus_source (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (ε : D) (hw : ε * β.w = ε) :
    Nat.card ((plusAct β δ α).node ε) = Nat.card (α.node ε) := by
  have hl : lam ε = 0 := by rw [← hw, map_mul, β.hl, mul_zero]
  let F : (plusAct β δ α).node ε → α.node ε := fun p =>
    ⟨p.1.1.1, congrArg (fun q : Plus β δ α => q.1.1) (show (plusAct β δ α).d ε p.1 = p.1 from p.2)⟩
  have hg0 : ∀ p : (plusAct β δ α).node ε, p.1.1.2 = 0 := by
    intro p
    refine AddMonoidHom.ext fun z => ?_
    have h1 : p.1.1.2 (lam ε * z) = p.1.1.2 z :=
      congrArg (fun q : Plus β δ α => q.1.2 z) (show (plusAct β δ α).d ε p.1 = p.1 from p.2)
    rw [← h1, hl, zero_mul, map_zero]
    rfl
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro p p' hpp
    have h1 : p.1.1.1 = p'.1.1.1 := congrArg (fun x : α.node ε => x.1) hpp
    exact Subtype.ext (Subtype.ext (Prod.ext h1 ((hg0 p).trans (hg0 p').symm)))
  · intro x
    have hx : α.d ε x.1 = x.1 := x.2
    have hwx : α.d β.w x.1 = x.1 := by
      have h2 : α.d β.w (α.d ε x.1) = α.d ε x.1 := by rw [← α.d_mul, mul_comm, hw]
      rw [hx] at h2
      exact h2
    refine ⟨⟨⟨(x.1, 0), mem_Plus.2 ⟨hwx, fun c _ => (α.d_zero c).symm,
      Finset.sum_eq_zero fun i _ => α.a_zero _⟩⟩, ?_⟩, ?_⟩
    · exact Subtype.ext (Prod.ext hx (AddMonoidHom.ext fun _ => rfl))
    · exact Subtype.ext rfl

end dims
end FAMIN

namespace FAMIN

section dims2
variable {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]
  {X' : Type} [AddCommGroup X'] {Y : Type} [AddCommGroup Y]

/-- Isomorphic actions have vertex parts of the same size. -/
theorem card_node_iso {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) (ε : D) :
    Nat.card (α.node ε) = Nat.card (γ.node ε) := by
  obtain ⟨e, he⟩ := h
  let F : α.node ε → γ.node ε := fun x =>
    ⟨e x.1, show γ.d ε (e x.1) = e x.1 from (he.d ε x.1).symm.trans (congrArg e x.2)⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro x x' hxx
    exact Subtype.ext (e.injective (congrArg (fun y : γ.node ε => y.1) hxx))
  · intro y
    have hy : γ.d ε y.1 = y.1 := y.2
    refine ⟨⟨e.symm y.1, ?_⟩, Subtype.ext (e.apply_symm_apply y.1)⟩
    show α.d ε (e.symm y.1) = e.symm y.1
    apply e.injective
    have h1 : e (α.d ε (e.symm y.1)) = γ.d ε (e (e.symm y.1)) := he.d ε (e.symm y.1)
    rw [h1, e.apply_symm_apply, hy]

/-- The source reflection of an action of the into class lies in the onto class. -/
theorem minus_onto (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') :
    Onto β δ (minusAct β δ α') := (reflMinus β δ α' h).onto

/-- The second round trip as an isomorphism of actions. -/
theorem iso_plus_minus (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') :
    Iso α' (plusAct β δ (minusAct β δ α')) := by
  obtain ⟨e, hd, ha⟩ := G1_plus_minus β δ α' h
  exact ⟨e, ⟨hd, ha⟩⟩

/-- The first round trip as an isomorphism of actions. -/
theorem iso_minus_plus (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X) (h : Onto β δ α) :
    Iso (minusAct β δ (plusAct β δ α)) α := by
  obtain ⟨e, hd, ha⟩ := G1_minus_plus β δ α h
  exact ⟨e, ⟨hd, ha⟩⟩

/-- Step C, the sink formula for the source reflection (from the first formula and the round trip). -/
theorem card_minus_sink [Finite A] [Finite X'] (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X')
    (h : Into β α') (ε : D) (hε : ε * ε = ε) (hw : ε * β.w = 0) :
    Nat.card (α'.node ε) * Nat.card ((minusAct β δ α').node ε) = Nat.card (Hsub (minusAct β δ α') ε) := by
  haveI := finite_minus β α'
  rw [card_node_iso (iso_plus_minus β δ α' h) ε]
  exact card_plus_sink β δ (minusAct β δ α') (minus_onto β δ α' h) ε hε hw

/-- Step C, the unreflected colour for the source reflection. -/
theorem card_minus_source (β : Bip lam rho) (δ : Dual rho) (α' : Act rho lam X') (h : Into β α') (ε : D)
    (hw : ε * β.w = ε) : Nat.card ((minusAct β δ α').node ε) = Nat.card (α'.node ε) := by
  rw [card_node_iso (iso_plus_minus β δ α' h) ε]
  exact (card_plus_source β δ (minusAct β δ α') ε hw).symm

end dims2
end FAMIN

namespace FAMIN

section classes
variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]

/-- A species with its dual data: the target-side and source-side maps, the colour idempotent of the sources and
the dual-basis data on both sides. -/
structure Sys (FD : B → Type) [∀ i, Field (FD i)] (A : Type) [CommRing A] where
  lam : (∀ i, FD i) →+* A
  rho : (∀ i, FD i) →+* A
  β : Bip lam rho
  δ : Dual rho
  δ' : Dual lam

/-- The reversed species. -/
def Sys.swap (s : Sys FD A) : Sys FD A := ⟨s.rho, s.lam, s.β.swap, s.δ', s.δ⟩

/-- Step E: the class of the actions obtained from the simple action at the vertex `j`, a sink of the species
reversed `r` times, by `r` source reflections. -/
def Cls (j : B) : ℕ → ∀ (s : Sys FD A) (X : Type) [AddCommGroup X], Act s.lam s.rho X → Prop
  | 0, s, _, _, α => s.β.w j = 0 ∧ Iso (simpleAct s.lam s.rho j) α
  | r + 1, s, _, _, α => ∃ (X' : Type) (_ : AddCommGroup X') (α' : Act s.rho s.lam X'),
      Cls j r s.swap X' α' ∧ Into s.β α' ∧ Iso (minusAct s.β s.δ α') α

/-- Step E: the members of a class are indecomposable. -/
theorem Cls.indec (j : B) : ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X),
    Cls j r s X α → Indec α
  | 0, s, _, _, _, h => Indec.of_iso h.2 (simple_indec s.lam s.rho j)
  | r + 1, s, _, _, _, h => by
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    exact Indec.of_iso hiso (indec_minus s.β s.δ α' hin (Cls.indec j r s.swap X' α' hc))

/-- Step E: the members of a class are rigid. -/
theorem Cls.rigid [IsSemisimpleRing (∀ i, FD i)] (j : B) :
    ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X), Cls j r s X α → Rigid α
  | 0, s, _, _, _, h => Rigid.of_iso h.2 (simple_rigid s.β j h.1)
  | r + 1, s, _, _, _, h => by
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    exact Rigid.of_iso hiso (rigid_minus s.β s.δ α' hin (Cls.rigid j r s.swap X' α' hc))

/-- Step E: the members of a class are finite. -/
theorem Cls.finite [Finite A] [∀ i, Finite (FD i)] (j : B) :
    ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X), Cls j r s X α → Finite X
  | 0, _, _, _, _, h => by
    obtain ⟨e, _⟩ := h.2
    exact Finite.of_equiv _ e.toEquiv
  | r + 1, s, _, _, _, h => by
    obtain ⟨X', _, α', hc, _, hiso⟩ := h
    haveI : Finite X' := Cls.finite j r s.swap X' α' hc
    haveI := finite_minus s.β α'
    obtain ⟨e, _⟩ := hiso
    exact Finite.of_equiv _ e.toEquiv

/-- Step E: any two members of a class are isomorphic. -/
theorem Cls.unique (j : B) : ∀ (r : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X)
    (Y : Type) [AddCommGroup Y] (γ : Act s.lam s.rho Y), Cls j r s X α → Cls j r s Y γ → Iso α γ
  | 0, _, _, _, _, _, _, _, h, h' => Iso.trans (Iso.symm h.2) h'.2
  | r + 1, s, _, _, _, _, _, _, h, h' => by
    obtain ⟨X', _, α', hc, _, hiso⟩ := h
    obtain ⟨Y', _, γ', hc', _, hiso'⟩ := h'
    exact Iso.trans (Iso.symm hiso)
      (Iso.trans (Iso.minus s.β s.δ (Cls.unique j r s.swap X' α' Y' γ' hc hc')) hiso')

/-- Step E: a class is closed under isomorphism. -/
theorem Cls.of_iso (j : B) (r : ℕ) (s : Sys FD A) {X : Type} [AddCommGroup X] {α : Act s.lam s.rho X}
    {Y : Type} [AddCommGroup Y] {γ : Act s.lam s.rho Y} (hi : Iso α γ) (h : Cls j r s X α) : Cls j r s Y γ := by
  cases r with
  | zero => exact ⟨h.1, Iso.trans h.2 hi⟩
  | succ r =>
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    exact ⟨X', _, α', hc, hin, Iso.trans hiso hi⟩

/-- Step E, the forward step of the coverage: an action of the onto class whose sink reflection lies in the class
of `r` steps (for the reversed species) lies in the class of `r + 1` steps. -/
theorem Cls.step (j : B) (r : ℕ) (s : Sys FD A) {X : Type} [AddCommGroup X] (α : Act s.lam s.rho X)
    (ho : Onto s.β s.δ α) (h : Cls j r s.swap (Plus s.β s.δ α) (plusAct s.β s.δ α)) : Cls j (r + 1) s X α :=
  ⟨Plus s.β s.δ α, inferInstance, plusAct s.β s.δ α, h, fun y hw ha => plus_into s.β s.δ α y hw ha,
    iso_minus_plus s.β s.δ α ho⟩

/-- Step E, the base of the coverage: an indecomposable action outside the onto class lies in the class of zero
steps of one sink. -/
theorem Cls.base [IsSemisimpleRing (∀ i, FD i)] (s : Sys FD A) {X : Type} [AddCommGroup X]
    (α : Act s.lam s.rho X) (hi : Indec α) (hn : ¬ Onto s.β s.δ α) : ∃ j, Cls j 0 s X α := by
  obtain ⟨hw, ha⟩ := split_sink s.β s.δ α hi hn
  obtain ⟨j, hiso, hj⟩ := simple_unique α hi ha
  exact ⟨j, hj s.β.w hw, hiso⟩

end classes
end FAMIN

namespace FAMIN

section cover
variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]

/-- Step E, coverage reduced to a stopping bound: let `P s X α n` be any property of finite indecomposable actions
("the forward procedure stops within `n` steps") that forbids the onto class at `n = 0` and passes from `n + 1` to `n`
along the sink reflection of an action of the onto class. Then every finite indecomposable action with `P` for some
`n` lies in a class `Cls j r` with `r ≤ n`. -/
theorem Cls.cover [IsSemisimpleRing (∀ i, FD i)] [Finite A]
    (P : ∀ (s : Sys FD A) (X : Type) [AddCommGroup X], Act s.lam s.rho X → ℕ → Prop)
    (hzero : ∀ (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X),
      Finite X → Indec α → P s X α 0 → ¬ Onto s.β s.δ α)
    (hstep : ∀ (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X) (n : ℕ),
      Finite X → Indec α → P s X α (n + 1) → Onto s.β s.δ α →
        P s.swap (Plus s.β s.δ α) (plusAct s.β s.δ α) n) :
    ∀ (n : ℕ) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X),
      Finite X → Indec α → P s X α n → ∃ j r, r ≤ n ∧ Cls j r s X α
  | 0, s, X, _, α, hf, hi, hp => by
    obtain ⟨j, hj⟩ := Cls.base s α hi (hzero s X α hf hi hp)
    exact ⟨j, 0, le_refl 0, hj⟩
  | n + 1, s, X, _, α, hf, hi, hp => by
    by_cases ho : Onto s.β s.δ α
    · haveI := hf
      obtain ⟨j, r, hr, hc⟩ := Cls.cover P hzero hstep n s.swap (Plus s.β s.δ α) (plusAct s.β s.δ α)
        (finite_plus s.β s.δ α) (indec_plus s.β s.δ α ho hi) (hstep s X α n hf hi hp ho)
      exact ⟨j, r + 1, Nat.succ_le_succ hr, Cls.step j r s α ho hc⟩
    · obtain ⟨j, hj⟩ := Cls.base s α hi ho
      exact ⟨j, 0, Nat.zero_le _, hj⟩

end cover
end FAMIN

namespace FAMIN

/-- Two colour idempotents with the same element are equal. -/
theorem Bip.ext' {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {β γ : Bip lam rho}
    (h : β.w = γ.w) : β = γ := by
  cases β
  cases γ
  cases h
  rfl

/-- Reversing the colour idempotent twice gives it back: `1 - (1 - w) = w`. -/
theorem Bip.swap_swap {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} (β : Bip lam rho) :
    β.swap.swap = β := Bip.ext' (sub_sub_cancel 1 β.w)

/-- Step E, first point: the reversal of a species with dual data is an involution. -/
theorem Sys.swap_swap {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type}
    [CommRing A] (s : Sys FD A) : s.swap.swap = s := by
  cases s with
  | mk lam rho β δ δ' =>
    show (⟨lam, rho, β.swap.swap, δ, δ'⟩ : Sys FD A) = ⟨lam, rho, β, δ, δ'⟩
    rw [Bip.swap_swap]

end FAMIN

namespace FAMIN

section count
variable {D A : Type} [CommRing D] [CommRing A] {lam rho : D →+* A} {X : Type} [AddCommGroup X]

/-- The part of an action fixed by the zero element is the zero group. -/
theorem card_node_zero (α : Act lam rho X) : Nat.card (α.node 0) = 1 := by
  haveI : Subsingleton (α.node 0) := ⟨fun x y => Subtype.ext (by
    have hx : α.d 0 x.1 = x.1 := x.2
    have hy : α.d 0 y.1 = y.1 := y.2
    rw [← hx, ← hy, α.d_zerol, α.d_zerol])⟩
  exact Nat.card_of_subsingleton (0 : α.node 0)

/-- let `v i` be a finite family in the arrow bimodule with source-linear coordinate maps
`cf i` (expansion `c1`, linearity `c2`), and `η i` elements of the vertex algebra such that the coordinates are
orthogonal relative to `η` (`c3`) and the target-side support at `ε` is the source-side support at `η i` (`c4`, `c5`).
Then the source-linear maps supported at `ε` correspond to the families `x i` with `x i` fixed by `η i`. -/
theorem card_Hsub {ι : Type} [Fintype ι] [DecidableEq ι] (α : Act lam rho X) (ε : D)
    (v : ι → A) (cf : ι → A →+ D) (η : ι → D)
    (c1 : ∀ z, ∑ i, rho (cf i z) * v i = z)
    (c2 : ∀ i c z, cf i (rho c * z) = c * cf i z)
    (c3 : ∀ i k, cf i (v k) * η i = if i = k then η i else 0)
    (c4 : ∀ i, lam ε * v i = rho (η i) * v i)
    (c5 : ∀ i z, cf i (lam ε * z) = η i * cf i z) :
    Nat.card (Hsub α ε) = ∏ i, Nat.card (α.node (η i)) := by
  have hmem : ∀ (g : Hsub α ε) (i : ι), α.d (η i) (g.1 (v i)) = g.1 (v i) := by
    intro g i
    obtain ⟨h1, h2⟩ := mem_Hsub.mp g.2
    rw [← h1, ← c4, h2]
  let Φ : Hsub α ε → (∀ i, α.node (η i)) := fun g i => ⟨g.1 (v i), hmem g i⟩
  have hexp : ∀ (g : Hsub α ε) (z : A), g.1 z = ∑ i, α.d (cf i z) (g.1 (v i)) := by
    intro g z
    obtain ⟨h1, _⟩ := mem_Hsub.mp g.2
    have e : g.1 z = g.1 (∑ i, rho (cf i z) * v i) := by rw [c1 z]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => h1 _ _
  have hinj : Function.Injective Φ := by
    intro g g' hgg
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    rw [hexp g z, hexp g' z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (Φ g i).1 = (Φ g' i).1 := by rw [hgg]
    exact congrArg (α.d (cf i z)) hval
  have hsurj : Function.Surjective Φ := by
    intro x
    have hx : ∀ i, α.d (η i) (x i).1 = (x i).1 := fun i => (x i).2
    let g : A →+ X := AddMonoidHom.mk' (fun z => ∑ i, α.d (cf i z) (x i).1) (by
      intro z z'
      simp only [map_add, α.d_addl, Finset.sum_add_distrib])
    have hg : g ∈ Hsub α ε := by
      refine mem_Hsub.mpr ⟨fun c z => ?_, fun z => ?_⟩
      · show ∑ i, α.d (cf i (rho c * z)) (x i).1 = α.d c (∑ i, α.d (cf i z) (x i).1)
        rw [α.d_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [c2, α.d_mul]
      · show ∑ i, α.d (cf i (lam ε * z)) (x i).1 = ∑ i, α.d (cf i z) (x i).1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [c5, mul_comm, α.d_mul, hx]
    refine ⟨⟨g, hg⟩, ?_⟩
    funext k
    apply Subtype.ext
    show ∑ i, α.d (cf i (v k)) (x i).1 = (x k).1
    rw [Finset.sum_eq_single k]
    · have h := c3 k k
      rw [if_pos rfl] at h
      calc α.d (cf k (v k)) (x k).1 = α.d (cf k (v k)) (α.d (η k) (x k).1) := by rw [hx k]
        _ = α.d (cf k (v k) * η k) (x k).1 := (α.d_mul _ _ _).symm
        _ = (x k).1 := by rw [h, hx k]
    · intro i _ hne
      calc α.d (cf i (v k)) (x i).1 = α.d (cf i (v k)) (α.d (η i) (x i).1) := by rw [hx i]
        _ = α.d (cf i (v k) * η i) (x i).1 := (α.d_mul _ _ _).symm
        _ = 0 := by rw [c3 i k, if_neg hne, α.d_zerol]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_pi]

end count

section countpi
variable {B E : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] (FD : B → Type) (FA : E → Type)
  [∀ i, Field (FD i)] [∀ e, Field (FA e)] [∀ e, Finite (FA e)] (s t : E → B)
  (φs : ∀ e, FD (s e) →+* FA e) (φt : ∀ e, FD (t e) →+* FA e)
  (lam rho : (∀ i, FD i) →+* (∀ e, FA e))

/-- for a species whose arrow bimodule is a finite product of fields indexed by the edges,
the edge `e` running from `s e` to `t e`, with the source-side degree `r e`, the source-linear maps out of the arrow
bimodule into an action that are supported at the vertex `j` are as many as the product, over the edges `e` into `j`,
of the `r e`-th power of the size of the vertex part at the source of `e`. -/
theorem card_Hsub_pi (hrho : ∀ c e, rho c e = φs e (c (s e))) (hlam : ∀ c e, lam c e = φt e (c (t e)))
    (r : E → ℕ) (hr : ∀ e, Nat.card (FA e) = Nat.card (FD (s e)) ^ r e)
    {X : Type} [AddCommGroup X] (α : Act lam rho X) (j : B) :
    Nat.card (Hsub α (Pi.single j 1)) =
      ∏ e ∈ Finset.univ.filter (fun e => t e = j), Nat.card (α.node (Pi.single (s e) 1)) ^ r e := by
  letI alg : ∀ e, Algebra (FD (s e)) (FA e) := fun e => (φs e).toAlgebra
  haveI finF : ∀ e, Finite (FD (s e)) := fun e => Finite.of_injective (φs e) (φs e).injective
  haveI fd : ∀ e, FiniteDimensional (FD (s e)) (FA e) := fun e => Module.Finite.of_finite
  let n : E → ℕ := fun e => Module.finrank (FD (s e)) (FA e)
  let b : ∀ e, Module.Basis (Fin (n e)) (FD (s e)) (FA e) := fun e => Module.finBasis (FD (s e)) (FA e)
  have hsm : ∀ (e : E) (c : FD (s e)) (z : FA e), φs e c * z = c • z := fun e c z => (Algebra.smul_def c z).symm
  have hn : ∀ e, n e = r e := by
    intro e
    haveI : Fintype (FD (s e)) := Fintype.ofFinite _
    haveI : Fintype (FA e) := Fintype.ofFinite _
    have h1 : Nat.card (FA e) = Nat.card (FD (s e)) ^ n e := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Module.card_eq_pow_finrank
    have h2 : 1 < Nat.card (FD (s e)) := Finite.one_lt_card
    exact Nat.pow_right_injective h2 (h1.symm.trans (hr e))
  let v : (Σ e, Fin (n e)) → (∀ e, FA e) := fun p => Pi.single p.1 (b p.1 p.2)
  let cf : (Σ e, Fin (n e)) → (∀ e, FA e) →+ (∀ i, FD i) := fun p =>
    AddMonoidHom.mk' (fun z => Pi.single (s p.1) ((b p.1).repr (z p.1) p.2)) (by
      intro z z'
      rw [Pi.add_apply, map_add, Finsupp.add_apply, Pi.single_add])
  let ηE : E → (∀ i, FD i) := fun e => if t e = j then Pi.single (s e) 1 else 0
  have c1 : ∀ z : (∀ e, FA e), ∑ p : Σ e, Fin (n e), rho (cf p z) * v p = z := by
    intro z
    rw [Fintype.sum_sigma]
    funext e'
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · rw [Finset.sum_apply]
      calc ∑ i : Fin (n e'), (rho (cf ⟨e', i⟩ z) * v ⟨e', i⟩) e'
          = ∑ i : Fin (n e'), (b e').repr (z e') i • b e' i := Finset.sum_congr rfl fun i _ => by
            show rho (Pi.single (s e') ((b e').repr (z e') i)) e' * (Pi.single e' (b e' i) : ∀ e, FA e) e' = _
            rw [hrho, Pi.single_eq_same, Pi.single_eq_same, hsm]
        _ = z e' := (b e').sum_repr (z e')
    · intro e _ hne
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      show rho (cf ⟨e, i⟩ z) e' * (Pi.single e (b e i) : ∀ e, FA e) e' = 0
      rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ e') h
  have c2 : ∀ (p : Σ e, Fin (n e)) (c : ∀ i, FD i) (z : ∀ e, FA e), cf p (rho c * z) = c * cf p z := by
    intro p c z
    show Pi.single (s p.1) ((b p.1).repr ((rho c * z) p.1) p.2) =
      c * Pi.single (s p.1) ((b p.1).repr (z p.1) p.2)
    rw [Pi.mul_apply, hrho, hsm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    funext i
    by_cases h : i = s p.1
    · subst h
      rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  have c3 : ∀ p q : Σ e, Fin (n e), cf p (v q) * ηE p.1 = if p = q then ηE p.1 else 0 := by
    rintro ⟨e, i⟩ ⟨e', k⟩
    show Pi.single (s e) ((b e).repr ((Pi.single e' (b e' k) : ∀ e, FA e) e) i) * ηE e = _
    by_cases he : e = e'
    · subst he
      rw [Pi.single_eq_same, Module.Basis.repr_self_apply]
      by_cases hik : k = i
      · subst hik
        rw [if_pos rfl, if_pos rfl]
        show Pi.single (s e) 1 * (if t e = j then Pi.single (s e) 1 else 0) =
          if t e = j then Pi.single (s e) 1 else 0
        split_ifs
        · rw [← Pi.single_mul, mul_one]
        · rw [mul_zero]
      · rw [if_neg hik, Pi.single_zero, zero_mul, if_neg]
        intro h
        exact hik (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
    · rw [Pi.single_eq_of_ne he, map_zero, Finsupp.zero_apply, Pi.single_zero, zero_mul, if_neg]
      intro h
      exact he (congrArg Sigma.fst h)
  have c4 : ∀ p : Σ e, Fin (n e), lam (Pi.single j 1) * v p = rho (ηE p.1) * v p := by
    rintro ⟨e, i⟩
    funext e'
    show lam (Pi.single j 1) e' * (Pi.single e (b e i) : ∀ e, FA e) e' =
      rho (ηE e) e' * (Pi.single e (b e i) : ∀ e, FA e) e'
    by_cases he : e' = e
    · subst he
      rw [hlam, hrho]
      show φt e' ((Pi.single j 1 : ∀ i, FD i) (t e')) * _ =
        φs e' ((if t e' = j then Pi.single (s e') 1 else 0 : ∀ i, FD i) (s e')) * _
      by_cases htj : t e' = j
      · have h1 : (Pi.single j 1 : ∀ i, FD i) (t e') = 1 := by
          rw [← htj]
          exact Pi.single_eq_same _ _
        rw [if_pos htj, h1, Pi.single_eq_same, Pi.single_eq_same, map_one, map_one]
      · have h0 : (Pi.single j 1 : ∀ i, FD i) (t e') = 0 := Pi.single_eq_of_ne htj _
        rw [if_neg htj, h0, Pi.zero_apply, map_zero, map_zero]
    · rw [Pi.single_eq_of_ne he, mul_zero, mul_zero]
  have c5 : ∀ (p : Σ e, Fin (n e)) (z : ∀ e, FA e), cf p (lam (Pi.single j 1) * z) = ηE p.1 * cf p z := by
    rintro ⟨e, i⟩ z
    show Pi.single (s e) ((b e).repr ((lam (Pi.single j 1) * z) e) i) =
      (if t e = j then Pi.single (s e) 1 else 0) * Pi.single (s e) ((b e).repr (z e) i)
    rw [Pi.mul_apply, hlam]
    by_cases htj : t e = j
    · have h1 : (Pi.single j 1 : ∀ i, FD i) (t e) = 1 := by
        rw [← htj]
        exact Pi.single_eq_same _ _
      rw [if_pos htj, h1, map_one, one_mul, ← Pi.single_mul, one_mul]
    · have h0 : (Pi.single j 1 : ∀ i, FD i) (t e) = 0 := Pi.single_eq_of_ne htj _
      simp only [if_neg htj, h0, map_zero, zero_mul, Finsupp.zero_apply, Pi.single_zero]
  rw [card_Hsub α (Pi.single j 1) v cf (fun p => ηE p.1) c1 c2 c3 c4 c5, Fintype.prod_sigma, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn e]
  show Nat.card (α.node (if t e = j then Pi.single (s e) 1 else 0)) ^ r e = _
  split_ifs with h
  · rfl
  · rw [card_node_zero, one_pow]

/-- for an action of the onto class and a sink `j`, the vertex part at `j` of the
sink reflection times the vertex part at `j` of the action has as many elements as the product, over the edges `e`
into `j`, of the `r e`-th power of the size of the vertex part at the source of `e`. -/
theorem card_plus_sink_pi (hrho : ∀ c e, rho c e = φs e (c (s e))) (hlam : ∀ c e, lam c e = φt e (c (t e)))
    (r : E → ℕ) (hr : ∀ e, Nat.card (FA e) = Nat.card (FD (s e)) ^ r e)
    {X : Type} [AddCommGroup X] [Finite X] (β : Bip lam rho) (δ : Dual rho) (α : Act lam rho X)
    (h : Onto β δ α) (j : B) (hj : β.w j = 0) :
    Nat.card ((plusAct β δ α).node (Pi.single j 1)) * Nat.card (α.node (Pi.single j 1)) =
      ∏ e ∈ Finset.univ.filter (fun e => t e = j), Nat.card (α.node (Pi.single (s e) 1)) ^ r e := by
  rw [← card_Hsub_pi FD FA s t φs φt lam rho hrho hlam r hr α j]
  refine card_plus_sink β δ α h (Pi.single j 1) ?_ ?_
  · rw [← Pi.single_mul, mul_one]
  · funext i
    show (Pi.single j 1 : ∀ i, FD i) i * β.w i = 0
    by_cases hi : i = j
    · subst hi
      rw [Pi.single_eq_same, one_mul, hj]
    · rw [Pi.single_eq_of_ne hi, zero_mul]

end countpi
end FAMIN

namespace FAMIN

section family
variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]

/-- The species (for `true`) and its reversal (for `false`): the index is the colour reflected first. -/
def sysB (s0 : Sys FD A) : Bool → Sys FD A
  | true => s0
  | false => s0.swap

theorem sysB_swap (s0 : Sys FD A) (b : Bool) : (sysB s0 b).swap = sysB s0 (!b) := by
  cases b
  · exact Sys.swap_swap s0
  · rfl

/-- The sizes of the vertex parts of an action. -/
noncomputable def cnt {lam rho : (∀ i, FD i) →+* A} {X : Type} [AddCommGroup X] (α : Act lam rho X) : B → ℕ :=
  fun i => Nat.card (α.node (Pi.single i 1))

theorem cnt_iso {lam rho : (∀ i, FD i) →+* A} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {α : Act lam rho X} {γ : Act lam rho Y} (h : Iso α γ) : cnt α = cnt γ :=
  funext fun i => card_node_iso h (Pi.single i 1)

/-- The stopping property: the alternating procedure from `z`, first colour `b`, leaves `G` within `n + 1` steps. -/
def Stops {V : Type} (R : Bool → V → V) (G : V → Prop) : ℕ → Bool → V → Prop
  | 0, b, z => ¬ G (R b z)
  | n + 1, b, z => ¬ G (R b z) ∨ Stops R G n (!b) (R b z)

/-- The root interface of step D for a species `s0`: a vector `vec` of the sizes of the vertex parts, the two colour
reflections `R b`, the admissible vectors `G`, the positive roots `Φ` inside the roots `Ψ`, the simple roots `σ`, the
scales `τ` and the colouring, with the reflection formula on the onto class (`refl`), the termination (`stop`) and the
root lemmas as fields. -/
structure Roots (s0 : Sys FD A) (V : Type) [AddCommGroup V] [Module ℝ V] where
  vec : (B → ℕ) → V
  R : Bool → V → V
  G : V → Prop
  Φ : Set V
  Ψ : Set V
  σ : B → V
  τ : B → ℝ
  colr : B → Bool
  τ_pos : ∀ i, 0 < τ i
  G_vec : ∀ n, G (vec n)
  G_smul : ∀ (c : ℝ) (v : V), 0 < c → G v → G (c • v)
  R_R : ∀ b v, R b (R b v) = v
  R_smul : ∀ (b : Bool) (c : ℝ) (v : V), R b (c • v) = c • R b v
  refl : ∀ (b : Bool) (X : Type) [AddCommGroup X] (α : Act (sysB s0 b).lam (sysB s0 b).rho X), Finite X →
    Onto (sysB s0 b).β (sysB s0 b).δ α →
    vec (cnt (plusAct (sysB s0 b).β (sysB s0 b).δ α)) = R b (vec (cnt α))
  stop : ∀ (b : Bool) (v : V), G v → v ≠ 0 → ∃ n, Stops R G n b v
  vec_ne : ∀ (X : Type) [AddCommGroup X] (α : Act s0.lam s0.rho X), Finite X → Indec α → vec (cnt α) ≠ 0
  Φ_ne : ∀ x ∈ Φ, x ≠ 0
  Φ_G : ∀ x ∈ Φ, G x
  step : ∀ (b : Bool) (x : V), x ∈ Φ → (∃ i, colr i = b ∧ x = σ i) ∨ R b x ∈ Φ
  R_σ : ∀ i, R (colr i) (σ i) = -σ i
  neg_σ : ∀ (i : B) (c : ℝ), 0 < c → ¬ G (-(c • σ i))
  σ_inj : ∀ (i i' : B) (c : ℝ), 0 < c → σ i' = c • σ i → i = i'
  σ_Ψ : ∀ i, σ i ∈ Ψ
  R_Ψ : ∀ (b : Bool) (x : V), x ∈ Ψ → R b x ∈ Ψ
  pos : ∀ x ∈ Ψ, ∀ c : ℝ, 0 < c → G (c • x) → x ∈ Φ
  simple : ∀ (lam rho : (∀ i, FD i) →+* A) (j : B), vec (cnt (simpleAct lam rho j)) = τ j • σ j
  sink : ∀ i, colr i = true → s0.β.w i = 0
  source : ∀ i, colr i = false → s0.β.w i = 1

variable {s0 : Sys FD A} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A vertex of colour `b` is a sink of the species indexed by `b`. -/
theorem Roots.w_zero (I : Roots s0 V) (b : Bool) (i : B) (h : I.colr i = b) : (sysB s0 b).β.w i = 0 := by
  cases b
  · show (1 - s0.β.w) i = 0
    rw [Pi.sub_apply, Pi.one_apply, I.source i h, sub_self]
  · exact I.sink i h

/-- A sink of the species indexed by `b` has colour `b`. -/
theorem Roots.colr_of_zero (I : Roots s0 V) (b : Bool) (i : B) (h : (sysB s0 b).β.w i = 0) : I.colr i = b := by
  cases b
  · cases hc : I.colr i
    · rfl
    · exfalso
      have h' : (1 : FD i) - s0.β.w i = 0 := h
      rw [I.sink i hc, sub_zero] at h'
      exact one_ne_zero h'
  · cases hc : I.colr i
    · exfalso
      have h' : s0.β.w i = 0 := h
      rw [I.source i hc] at h'
      exact one_ne_zero h'
    · rfl

/-- The reflection formula for the source reflection on the into class, from the formula on the onto class, the
round trip and the involution. -/
theorem Roots.refl_minus [Finite A] (I : Roots s0 V) (b : Bool) (X' : Type) [AddCommGroup X']
    (α' : Act (sysB s0 b).rho (sysB s0 b).lam X') (hf : Finite X') (hin : Into (sysB s0 b).β α') :
    I.vec (cnt (minusAct (sysB s0 b).β (sysB s0 b).δ α')) = I.R b (I.vec (cnt α')) := by
  haveI := hf
  have h1 := I.refl b _ (minusAct (sysB s0 b).β (sysB s0 b).δ α') (finite_minus (sysB s0 b).β α')
    (minus_onto (sysB s0 b).β (sysB s0 b).δ α' hin)
  have h2 : cnt α' = cnt (plusAct (sysB s0 b).β (sysB s0 b).δ (minusAct (sysB s0 b).β (sysB s0 b).δ α')) :=
    cnt_iso (iso_plus_minus (sysB s0 b).β (sysB s0 b).δ α' hin)
  rw [h2, h1, I.R_R]

/-- The stopping property carried through `Cls.cover`: the species is the given one or its reversal. -/
abbrev Roots.P (I : Roots s0 V) (s : Sys FD A) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X) (n : ℕ) : Prop :=
  ∃ b, s = sysB s0 b ∧ Stops I.R I.G n b (I.vec (cnt α))

/-- a finite indecomposable action whose vector stops within `n + 1` steps lies in a class. -/
theorem Roots.cover [IsSemisimpleRing (∀ i, FD i)] [Finite A] (I : Roots s0 V) (n : ℕ) (b : Bool) (X : Type)
    [AddCommGroup X] (α : Act (sysB s0 b).lam (sysB s0 b).rho X) (hf : Finite X) (hi : Indec α)
    (hs : Stops I.R I.G n b (I.vec (cnt α))) : ∃ j r, r ≤ n ∧ Cls j r (sysB s0 b) X α := by
  have hp : I.P (sysB s0 b) X α n := Exists.intro b (And.intro rfl hs)
  refine Cls.cover (fun s X _ α n => I.P s X α n) ?_ ?_ n (sysB s0 b) X α hf hi hp
  · intro s X _ α hf _ hp ho
    obtain ⟨b, hb, hs⟩ := hp
    subst hb
    have h1 := I.refl b X α hf ho
    have hs0 : ¬ I.G (I.R b (I.vec (cnt α))) := hs
    exact hs0 (by rw [← h1]; exact I.G_vec _)
  · intro s X _ α n hf _ hp ho
    obtain ⟨b, hb, hs⟩ := hp
    subst hb
    have h1 := I.refl b X α hf ho
    have hs' : ¬ I.G (I.R b (I.vec (cnt α))) ∨ Stops I.R I.G n (!b) (I.R b (I.vec (cnt α))) := hs
    show ∃ b', (sysB s0 b).swap = sysB s0 b' ∧
      Stops I.R I.G n b' (I.vec (cnt (plusAct (sysB s0 b).β (sysB s0 b).δ α)))
    refine Exists.intro (!b) (And.intro (sysB_swap s0 b) ?_)
    rcases hs' with h0 | h0
    · exact absurd (by rw [← h1]; exact I.G_vec _) h0
    · rw [h1]
      exact h0

/-- The vector of a member of a class is the scale at its end vertex times a root. -/
theorem Roots.trace [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) :
    ∀ (r : ℕ) (b : Bool) (s : Sys FD A), s = sysB s0 b →
      ∀ (j : B) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X), Cls j r s X α →
        ∃ x ∈ I.Ψ, I.vec (cnt α) = I.τ j • x
  | 0, b, s, hs, j, X, _, α, h => by
    subst hs
    refine ⟨I.σ j, I.σ_Ψ j, ?_⟩
    rw [← cnt_iso h.2, I.simple]
  | r + 1, b, s, hs, j, X, _, α, h => by
    subst hs
    obtain ⟨X', _, α', hc, hin, hiso⟩ := h
    obtain ⟨x, hx, hv⟩ := Roots.trace I r (!b) (sysB s0 b).swap (sysB_swap s0 b) j X' α' hc
    have hf : Finite X' := Cls.finite j r (sysB s0 b).swap X' α' hc
    have hv' : I.vec (cnt α') = I.τ j • x := hv
    refine ⟨I.R b x, I.R_Ψ b x hx, ?_⟩
    rw [← cnt_iso hiso, I.refl_minus b X' α' hf hin, hv', I.R_smul]

/-- every finite indecomposable action of the species lies in a class, and its vector is the
scale at the end vertex times a positive root. -/
theorem Roots.classify [IsSemisimpleRing (∀ i, FD i)] [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V)
    (X : Type) [AddCommGroup X] (α : Act s0.lam s0.rho X) (hf : Finite X) (hi : Indec α) :
    ∃ x ∈ I.Φ, ∃ j r, Cls j r s0 X α ∧ I.vec (cnt α) = I.τ j • x := by
  obtain ⟨n, hn⟩ := I.stop true (I.vec (cnt α)) (I.G_vec _) (I.vec_ne X α hf hi)
  obtain ⟨j, r, _, hc⟩ := I.cover n true X α hf hi hn
  obtain ⟨x, hx, hv⟩ := I.trace r true s0 rfl j X α hc
  exact ⟨x, I.pos x hx (I.τ j) (I.τ_pos j) (by rw [← hv]; exact I.G_vec _), j, r, hc, hv⟩

/-- the simple action at a vertex of colour `b` realizes its simple root. -/
theorem Roots.realize_base (I : Roots s0 V) (b : Bool) (i : B) (hi : I.colr i = b) :
    ∃ (j : B) (r : ℕ) (X : Type) (_ : AddCommGroup X) (α : Act (sysB s0 b).lam (sysB s0 b).rho X),
      Cls j r (sysB s0 b) X α ∧ I.vec (cnt α) = I.τ j • I.σ i :=
  ⟨i, 0, FD i, inferInstance, simpleAct (sysB s0 b).lam (sysB s0 b).rho i,
    ⟨I.w_zero b i hi, Iso.refl _⟩, I.simple _ _ i⟩

/-- a positive root whose alternating sequence stops within `n + 1` steps
is realized by a member of a class; every source reflection on the way is eligible. -/
theorem Roots.realize_aux [IsSemisimpleRing (∀ i, FD i)] [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) :
    ∀ (n : ℕ) (b : Bool) (s : Sys FD A), s = sysB s0 b → ∀ x ∈ I.Φ, Stops I.R I.G n b x →
      ∃ (j : B) (r : ℕ) (X : Type) (_ : AddCommGroup X) (α : Act s.lam s.rho X),
        Cls j r s X α ∧ I.vec (cnt α) = I.τ j • x
  | 0, b, s, hs, x, hx, hst => by
    subst hs
    rcases I.step b x hx with ⟨i, hi, hxi⟩ | hR
    · subst hxi
      exact I.realize_base b i hi
    · exact absurd (I.Φ_G _ hR) hst
  | n + 1, b, s, hs, x, hx, hst => by
    subst hs
    rcases I.step b x hx with ⟨i, hi, hxi⟩ | hR
    · subst hxi
      exact I.realize_base b i hi
    · have hG : I.G (I.R b x) := I.Φ_G _ hR
      have hst' : ¬ I.G (I.R b x) ∨ Stops I.R I.G n (!b) (I.R b x) := hst
      have hst2 : Stops I.R I.G n (!b) (I.R b x) := hst'.resolve_left (fun h => h hG)
      obtain ⟨j, r, X', _, α', hc, hv⟩ :=
        Roots.realize_aux I n (!b) (sysB s0 b).swap (sysB_swap s0 b) (I.R b x) hR hst2
      have hf : Finite X' := Cls.finite j r (sysB s0 b).swap X' α' hc
      have hind : Indec α' := Cls.indec j r (sysB s0 b).swap X' α' hc
      have hin : Into (sysB s0 b).β α' := by
        by_contra hno
        obtain ⟨hw, ha⟩ := split_source (sysB s0 b).β α' hind hno
        obtain ⟨i, hiso, hi⟩ := simple_unique α' hind ha
        have hci : I.colr i = b := I.colr_of_zero b i (hi (sysB s0 b).β.w hw)
        have h1 : I.vec (cnt α') = I.τ i • I.σ i := by rw [← cnt_iso hiso, I.simple]
        have h3 : I.R b (I.τ j • I.R b x) = I.R b (I.τ i • I.σ i) := by rw [← hv, h1]
        rw [I.R_smul, I.R_R, I.R_smul, ← hci, I.R_σ, smul_neg] at h3
        exact I.neg_σ i (I.τ i) (I.τ_pos i) (by
          rw [← h3]
          exact I.G_smul (I.τ j) x (I.τ_pos j) (I.Φ_G x hx))
      refine ⟨j, r + 1, Minus (sysB s0 b).β α', inferInstance, minusAct (sysB s0 b).β (sysB s0 b).δ α',
        ⟨X', inferInstance, α', hc, hin, Iso.refl _⟩, ?_⟩
      refine Eq.trans (I.refl_minus b X' α' hf hin) ?_
      show I.R b (I.vec (cnt α')) = I.τ j • x
      rw [hv, I.R_smul, I.R_R]

/-- every positive root is the vector, up to the scale at the end vertex, of a member of a
class of the species. -/
theorem Roots.realize [IsSemisimpleRing (∀ i, FD i)] [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) (x : V)
    (hx : x ∈ I.Φ) : ∃ (j : B) (r : ℕ) (X : Type) (_ : AddCommGroup X) (α : Act s0.lam s0.rho X),
      Cls j r s0 X α ∧ I.vec (cnt α) = I.τ j • x := by
  obtain ⟨n, hn⟩ := I.stop true x (I.Φ_G x hx) (I.Φ_ne x hx)
  exact I.realize_aux n true s0 rfl x hx hn

/-- A member of a class of zero steps and a member of a class of at least one step have no proportional vectors. -/
theorem Roots.sep_aux [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) (b : Bool) (j j' : B) (r' : ℕ)
    (X : Type) [AddCommGroup X] (α : Act (sysB s0 b).lam (sysB s0 b).rho X)
    (X' : Type) [AddCommGroup X'] (α' : Act (sysB s0 b).lam (sysB s0 b).rho X')
    (h : Cls j 0 (sysB s0 b) X α) (h' : Cls j' (r' + 1) (sysB s0 b) X' α')
    (c : ℝ) (hc : 0 < c) (hv : I.vec (cnt α') = c • I.vec (cnt α)) : False := by
  obtain ⟨Y, _, γ, hcY, hin, hiso⟩ := h'
  have hf : Finite Y := Cls.finite j' r' (sysB s0 b).swap Y γ hcY
  have hcj : I.colr j = b := I.colr_of_zero b j h.1
  have h1 : I.vec (cnt α) = I.τ j • I.σ j := by rw [← cnt_iso h.2, I.simple]
  have h2 : I.vec (cnt α') = I.R b (I.vec (cnt γ)) := by rw [← cnt_iso hiso, I.refl_minus b Y γ hf hin]
  have h4 : I.R b (I.vec (cnt α')) = I.vec (cnt γ) := by rw [h2, I.R_R]
  have h3 : I.vec (cnt γ) = -((c * I.τ j) • I.σ j) := by
    rw [← h4, hv, h1, I.R_smul, I.R_smul, ← hcj, I.R_σ, smul_neg, smul_neg, smul_smul]
  exact I.neg_σ j (c * I.τ j) (mul_pos hc (I.τ_pos j)) (by rw [← h3]; exact I.G_vec _)

/-- two members of classes of one species with proportional vectors lie in the same class. -/
theorem Roots.sep [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) :
    ∀ (r r' : ℕ) (b : Bool) (s : Sys FD A), s = sysB s0 b →
      ∀ (j j' : B) (X : Type) [AddCommGroup X] (α : Act s.lam s.rho X) (X' : Type) [AddCommGroup X']
        (α' : Act s.lam s.rho X'), Cls j r s X α → Cls j' r' s X' α' →
        ∀ c : ℝ, 0 < c → I.vec (cnt α') = c • I.vec (cnt α) → r = r' ∧ j = j'
  | 0, 0, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    have h1 : I.vec (cnt α) = I.τ j • I.σ j := by rw [← cnt_iso h.2, I.simple]
    have h1' : I.vec (cnt α') = I.τ j' • I.σ j' := by rw [← cnt_iso h'.2, I.simple]
    have h5 : I.τ j' • I.σ j' = c • (I.τ j • I.σ j) := by rw [← h1', hv, h1]
    have hne : I.τ j' ≠ 0 := (I.τ_pos j').ne'
    refine ⟨rfl, I.σ_inj j j' (c * I.τ j / I.τ j') (div_pos (mul_pos hc (I.τ_pos j)) (I.τ_pos j')) ?_⟩
    calc I.σ j' = (I.τ j')⁻¹ • (I.τ j' • I.σ j') := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (c * I.τ j / I.τ j') • I.σ j := by
        rw [h5, smul_smul, smul_smul]
        congr 1
        ring
  | 0, r' + 1, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    exact (I.sep_aux b j j' r' X α X' α' h h' c hc hv).elim
  | r + 1, 0, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    refine (I.sep_aux b j' j r X' α' X α h' h c⁻¹ (inv_pos.mpr hc) ?_).elim
    rw [hv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  | r + 1, r' + 1, b, s, hs, j, j', X, _, α, X', _, α', h, h', c, hc, hv => by
    subst hs
    obtain ⟨Y, _, γ, hcY, hin, hiso⟩ := h
    obtain ⟨Y', _, γ', hcY', hin', hiso'⟩ := h'
    have hf : Finite Y := Cls.finite j r (sysB s0 b).swap Y γ hcY
    have hf' : Finite Y' := Cls.finite j' r' (sysB s0 b).swap Y' γ' hcY'
    have h2 : I.vec (cnt α) = I.R b (I.vec (cnt γ)) := by rw [← cnt_iso hiso, I.refl_minus b Y γ hf hin]
    have h2' : I.vec (cnt α') = I.R b (I.vec (cnt γ')) := by
      rw [← cnt_iso hiso', I.refl_minus b Y' γ' hf' hin']
    have h4 : I.R b (I.vec (cnt α')) = I.vec (cnt γ') := by rw [h2', I.R_R]
    have h3 : I.vec (cnt γ') = c • I.vec (cnt γ) := by rw [← h4, hv, h2, I.R_smul, I.R_R]
    obtain ⟨hr, hj⟩ :=
      Roots.sep I r r' (!b) (sysB s0 b).swap (sysB_swap s0 b) j j' Y γ Y' γ' hcY hcY' c hc h3
    exact ⟨congrArg Nat.succ hr, hj⟩

/-- two members of classes of the species whose vectors are the scales at their end vertices times one
vector are isomorphic. -/
theorem Roots.iso_of_vec [Finite A] [∀ i, Finite (FD i)] (I : Roots s0 V) (x : V) (j j' : B) (r r' : ℕ)
    (X : Type) [AddCommGroup X] (α : Act s0.lam s0.rho X) (X' : Type) [AddCommGroup X']
    (α' : Act s0.lam s0.rho X') (h : Cls j r s0 X α) (h' : Cls j' r' s0 X' α')
    (hv : I.vec (cnt α) = I.τ j • x) (hv' : I.vec (cnt α') = I.τ j' • x) : Iso α α' := by
  have hne : I.τ j ≠ 0 := (I.τ_pos j).ne'
  have e : I.τ j' / I.τ j * I.τ j = I.τ j' := by field_simp
  obtain ⟨hr, hj⟩ := I.sep r r' true s0 rfl j j' X α X' α' h h' (I.τ j' / I.τ j)
    (div_pos (I.τ_pos j') (I.τ_pos j)) (by rw [hv, hv', smul_smul, e])
  subst hr
  subst hj
  exact Cls.unique j r s0 X α X' α' h h'

end family
end FAMIN

section

namespace P6P34.Alternating

open F1 F16 P6V P6HLAY
open scoped ModuleCat.Algebra
open Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

noncomputable def col (c : Bool) (x : B →₀ ℝ) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) x

noncomputable def cut (x : B →₀ ℝ) := F49.tauC χ false x

noncomputable def last (i : B) : B →₀ ℝ := cut χ (-simpleRoot i)

noncomputable def firstRoot (i : B) : B →₀ ℝ := dv χ (-(last χ i))

theorem cut_mem {x : B →₀ ℝ} (hx : x ∈ aPos cs) : cut χ x ∈ aPos cs :=
  (F49.BaseApi.tau_aPos16 cs χ).1 false x hx

theorem cut_cut {x : B →₀ ℝ} (hx : x ∈ aPos cs) : cut χ (cut χ x) = x :=
  (F49.BaseApi.tau_eq16 cs χ).2.2.2 false x hx

theorem col_col (c : Bool) (x : B →₀ ℝ) : col χ c (col χ c x) = x :=
  F20.TauApi.TauInt.prod_prod_apply cs (F20.Glue.ofF16 χ) c x

theorem cut_inj {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (h : cut χ a = cut χ b) : a = b :=
  (cut_cut χ ha).symm.trans ((congrArg (cut χ) h).trans (cut_cut χ hb))

theorem negmem (i : B) : -simpleRoot i ∈ aPos cs :=
  (F16.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩)

theorem srpos (i : B) : simpleRoot i ∈ positiveRoots cs :=
  F20.TauApi.TauInt.simpleRoot_mem_positiveRoots cs i

theorem posmem {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) : x ∈ aPos cs :=
  (F16.mem_aPos cs x).mpr (Or.inl hx)

theorem last_white {i : B} (hi : χ.colour i = false) : last χ i = simpleRoot i :=
  F20.TauApi.TauInt.tauC_neg_simpleRoot_self (F20.Glue.ofF16 χ) hi

theorem last_black {i : B} (hi : χ.colour i = true) : last χ i = -simpleRoot i :=
  F20.TauApi.TauInt.tauC_neg_simpleRoot_of_ne (F20.Glue.ofF16 χ)
    (show χ.colour i ≠ false by simp [hi])

theorem first_dv (i : B) : firstRoot χ i = -(dv χ (last χ i)) :=
  map_neg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) _

theorem first_white {i : B} (hi : χ.colour i = false) :
    firstRoot χ i = simpleRoot i := by
  rw [first_dv, last_white χ hi]
  have e : dv χ (simpleRoot i) = -simpleRoot i :=
    F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hi
  rw [e, neg_neg]

theorem first_black {i : B} (hi : χ.colour i = true) :
    firstRoot χ i = col χ false (simpleRoot i) := by
  rw [firstRoot, last_black χ hi, neg_neg] <;> rfl

theorem first_pos (i : B) : firstRoot χ i ∈ positiveRoots cs := by
  cases ci : χ.colour i with
  | false => rw [first_white χ ci]; exact srpos (cs := cs) i
  | true =>
    rw [first_black χ ci]
    apply F20.TauApi.prod_mem_positiveRoots cs (F20.Glue.ofF16 χ) false _
      (srpos (cs := cs) i)
    intro j cj eq
    have ij : i = j := Finsupp.single_left_injective one_ne_zero eq
    change χ.colour j = false at cj
    exact Bool.noConfusion (ci.symm.trans (ij.symm ▸ cj))

theorem last_lab (i : B) : LastLab χ (last χ i) := by
  refine ⟨cut_mem χ (negmem (cs := cs) i), ?_⟩
  intro hn
  have hp := first_pos χ i
  apply F16.Glue.root_ne_zero cs hp.1
  ext j
  have p := hp.2 j
  have n := hn j
  rw [first_dv, Finsupp.neg_apply] at p
  rw [first_dv, Finsupp.neg_apply, Finsupp.zero_apply]
  linarith

theorem last_iff {a : B →₀ ℝ} : LastLab χ a ↔ ∃ i, a = last χ i := by
  constructor
  · intro ha
    rcases (F16.mem_aPos cs _).mp ha.1 with hp | ⟨i, rfl⟩
    · by_cases ex : ∃ i, χ.colour i = false ∧ a = simpleRoot i
      · obtain ⟨i, ci, ei⟩ := ex
        exact ⟨i, ei.trans (last_white χ ci).symm⟩
      · exact (ha.2 (F20.TauApi.prod_mem_positiveRoots cs (F20.Glue.ofF16 χ)
          false a hp (fun j cj ej => ex ⟨j, cj, ej⟩)).2).elim
    · cases ci : χ.colour i with
      | true => exact ⟨i, (last_black χ ci).symm⟩
      | false =>
        have eq : dv χ (-simpleRoot i) = simpleRoot i :=
          F20.TauApi.TauInt.prod_neg_simpleRoot_self cs (F20.Glue.ofF16 χ) ci
        exact (ha.2 (eq.symm ▸ (srpos (cs := cs) i).2)).elim
  · rintro ⟨i, rfl⟩
    exact last_lab χ i

theorem last_inj : Function.Injective (last χ) := by
  intro i j h
  have e : -simpleRoot i = (-simpleRoot j : B →₀ ℝ) :=
    cut_inj χ (negmem (cs := cs) i) (negmem (cs := cs) j) h
  exact Finsupp.single_left_injective one_ne_zero (neg_inj.mp e)

theorem last_rot (i : B) : Rphi χ (last χ i) = -(last χ i) := by
  cases ci : χ.colour i with
  | false =>
    rw [last_white χ ci]
    exact F49.C1Api.rphi_white χ i ci
  | true =>
    have eq : ∃ j, χ.colour j = true ∧ last χ i = -simpleRoot j :=
      ⟨i, ci, last_black χ ci⟩
    rw [Rphi]
    split <;> rfl

theorem last_succ (i : B) : ModLab χ (-(last χ i)) := by
  have mem := (F49.BaseApi.tau_aPos16 cs χ).2.mapsTo (last_lab χ i).1
  rw [last_rot] at mem
  exact ⟨mem, (first_pos χ i).2⟩

theorem first_iff {b : B →₀ ℝ} (hb : ModLab χ b) :
    (¬ ∃ a, ModLab χ a ∧ Rphi χ a = b) ↔ ∃ i, b = -(last χ i) := by
  have bij := (F49.BaseApi.tau_aPos16 cs χ).2
  constructor
  · intro pre
    obtain ⟨a, ha, eq⟩ := bij.surjOn hb.1
    have la : LastLab χ a := ⟨ha, fun hn => pre ⟨a, ⟨ha, hn⟩, eq⟩⟩
    obtain ⟨i, rfl⟩ := (last_iff χ).mp la
    exact ⟨i, eq.symm.trans (last_rot χ i)⟩
  · rintro ⟨i, rfl⟩ ⟨a, ha, eq⟩
    have same : a = last χ i := bij.injOn ha.1 (last_lab χ i).1
      (eq.trans (last_rot χ i).symm)
    exact (last_lab χ i).2 (same ▸ ha.2)

theorem cut_mod {a : B →₀ ℝ} (ha : ModLab χ a) : cut χ a = dv χ a := by
  change F49.tauC χ false a = _
  have ne : ¬ ∃ i, χ.colour i ≠ false ∧ a = -simpleRoot i := by
    rintro ⟨i, ci, rfl⟩
    have hi : χ.colour i = true := by
      cases h : χ.colour i with
      | false => exact (ci h).elim
      | true => rfl
    exact (last_lab χ i).2 (by rw [last_black χ hi]; exact ha.2)
  rw [F49.tauC, if_neg ne] <;> rfl

theorem mod_pos {a : B →₀ ℝ} (ha : ModLab χ a) : dv χ a ∈ positiveRoots cs := by
  have hx := cut_mem χ ha.1
  rw [cut_mod χ ha] at hx
  rcases (F16.mem_aPos cs _).mp hx with hp | ⟨i, hi⟩
  · exact hp
  · exact (F20.TauApi.TauInt.ne_neg_simpleRoot_of_nonneg ha.2 i hi).elim

theorem mod_of_pos {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    ModLab χ (cut χ x) ∧ dv χ (cut χ x) = x := by
  have hm := posmem hx
  have hm' := cut_mem χ hm
  have hn : IsNonneg (dv χ (cut χ x)) := by
    by_contra neg
    obtain ⟨i, hi⟩ := (last_iff χ).mp ⟨hm', neg⟩
    have contra := cut_inj χ hm (negmem (cs := cs) i) hi
    exact F20.TauApi.TauInt.ne_neg_simpleRoot_of_nonneg hx.2 i contra
  exact ⟨⟨hm', hn⟩, (cut_mod χ ⟨hm', hn⟩).symm.trans (cut_cut χ hm)⟩

theorem mod_bij : Set.BijOn (dv χ) {a | ModLab χ a} (positiveRoots cs) := by
  refine ⟨fun _ ha => mod_pos χ ha, ?_, ?_⟩
  · intro a ha b hb eq
    exact cut_inj χ ha.1 hb.1 ((cut_mod χ ha).trans (eq.trans (cut_mod χ hb).symm))
  · intro x hx
    exact ⟨cut χ x, (mod_of_pos χ hx).1, (mod_of_pos χ hx).2⟩

theorem rot_dv {a : B →₀ ℝ} (ha : ModLab χ a) :
    dv χ (Rphi χ a) = col χ false (col χ true (dv χ a)) := by
  have r := (F49.BaseApi.tau_eq16 cs χ).2.1 a
  have c : F49.tauC χ false a = dv χ a := cut_mod χ ha
  have b : F49.tauC χ true (dv χ a) = col χ true (dv χ a) :=
    F20.TauApi.tauC_of_nonneg cs (F20.Glue.ofF16 χ) true _ ha.2
  rw [r, c, b] <;> rfl

noncomputable def node [Nonempty B] (a : B →₀ ℝ) : B :=
  Function.invFun (last χ) a

theorem node_last [Nonempty B] (i : B) : node χ (last χ i) = i :=
  Function.leftInverse_invFun (last_inj χ) i

theorem last_node [Nonempty B] {a : B →₀ ℝ} (ha : LastLab χ a) :
    last χ (node χ a) = a := by
  obtain ⟨i, rfl⟩ := (last_iff χ).mp ha
  rw [node_last]

theorem node_bij [Nonempty B] : Set.BijOn (node χ) {a | LastLab χ a} Set.univ :=
  ⟨fun _ _ => Set.mem_univ _,
    fun _ ha _ hb eq => (last_node χ ha).symm.trans
      ((congrArg (last χ) eq).trans (last_node χ hb)),
    fun i _ => ⟨last χ i, last_lab χ i, node_last χ i⟩⟩

noncomputable def eps := F19.epsForm χ.colour

noncomputable def eul (x y : B →₀ ℝ) := -(eps χ (col χ true x) y)

noncomputable def degree := F26.fzDC (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs)

theorem eps_comm (x y : B →₀ ℝ) : eps χ x y = eps χ y x :=
  F19.FZ.epsForm_comm _ x y

theorem eps_sr (x : B →₀ ℝ) (i : B) :
    eps χ x (simpleRoot i) = (if χ.colour i then (1 : ℝ) else -1) * x i :=
  (eps_comm χ _ _).trans (F19.FZ.epsForm_simpleRoot_left _ i x)

theorem eps_dual (x y : B →₀ ℝ) :
    eps χ x (col χ false y) = -(eps χ (col χ true x) y) := by
  let c : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hh := F19.fz_b cs c.colour (F26.Glue.hc c) false x y
  change F19.epsForm c.colour x
      (F19.CoxeterSystem.geometricRepresentation cs (F19.tElt cs c.colour false) y) =
    -F19.epsForm c.colour
      (F19.CoxeterSystem.geometricRepresentation cs (F19.tElt cs c.colour true) x) y at hh
  rw [← F26.Glue.prod_eq_tElt cs c false, ← F26.Glue.prod_eq_tElt cs c true] at hh
  exact hh

theorem eul_cox (x y : B →₀ ℝ) :
    eul χ y (col χ false (col χ true x)) = -(eul χ x y) := by
  unfold eul
  rw [eps_dual χ, col_col, eps_comm χ y]

theorem eul_first (x : B →₀ ℝ) (i : B) : eul χ x (firstRoot χ i) = x i := by
  cases ci : χ.colour i with
  | false =>
    have h : col χ true x i = x i :=
      F20.TauApi.TauInt.prod_apply_of_colour_ne cs (F20.Glue.ofF16 χ) true x
        (show χ.colour i ≠ true by simp [ci])
    rw [eul, first_white χ ci, eps_sr, h]
    simp [ci]
  | true =>
    rw [eul, first_black χ ci, eps_dual, col_col, eps_sr]
    simp [ci]

theorem mxzero (x : ℝ) : max x 0 = 0 ↔ x ≤ 0 :=
  ⟨fun hx => (le_max_left _ _).trans_eq hx, fun hx => max_eq_right hx⟩

theorem deg_pos {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (hy : y ∈ positiveRoots cs) : degree χ x y = 0 ↔ 0 ≤ eul χ x y ∧ 0 ≤ eul χ y x := by
  have tx : F49.tauC χ true x = col χ true x :=
    F20.TauApi.tauC_of_nonneg cs (F20.Glue.ofF16 χ) true x hx.2
  have ty : F49.tauC χ true y = col χ true y :=
    F20.TauApi.tauC_of_nonneg cs (F20.Glue.ofF16 χ) true y hy.2
  change max (max (eps χ x (F49.tauC χ true y))
    (eps χ (F49.tauC χ true x) y)) 0 = 0 ↔ _
  rw [tx, ty, eps_comm χ x, mxzero, max_le_iff]
  rw [eul, eul, neg_nonneg, neg_nonneg, and_comm]

theorem deg_self {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) : 0 ≤ eul χ x x := by
  have ha := posmem hx
  obtain ⟨k, i, hi⟩ := F49.C1Api.exists_iterate_neg cs χ ha
  have hz : degree χ x x = 0 := by
    have h := F49.C1Api.fzDC_iterate cs χ ha ha k
    rw [hi, F49.C1Api.fzDC_neg cs χ i (negmem (cs := cs) i)] at h
    exact h.symm.trans (by norm_num [simpleRoot])
  exact ((deg_pos χ hx hx).mp hz).1

theorem comp_cut {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (ne : a ≠ b) : Compat χ a b ↔ degree χ (cut χ a) (cut χ b) = 0 := by
  let c : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have same : degree χ (cut χ a) (cut χ b) = degree χ a b :=
    (F26.hfz_fzDC cs c).2.2 false a ha b hb
  rw [same]
  exact (F49.C1Api.compat_iff_fzDC cs χ c rfl a ha b hb).trans
    ⟨fun t => t.1, fun z => ⟨z, ne⟩⟩

theorem comp_both {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (ne : a ≠ b) :
    (Compat χ a b ∧ Compat χ b a) ↔ degree χ (cut χ a) (cut χ b) = 0 := by
  have same : degree χ (cut χ b) (cut χ a) = degree χ (cut χ a) (cut χ b) :=
    F49.C1Api.fzDC_symm cs χ (cut_mem χ hb) (cut_mem χ ha)
  rw [comp_cut χ ha hb ne, comp_cut χ hb ha ne.symm, same, and_self]

theorem comp_modules {a b : B →₀ ℝ} (ha : ModLab χ a) (hb : ModLab χ b) (ne : a ≠ b) :
    (Compat χ a b ∧ Compat χ b a) ↔
      0 ≤ eul χ (dv χ a) (dv χ b) ∧ 0 ≤ eul χ (dv χ b) (dv χ a) := by
  rw [comp_both χ ha.1 hb.1 ne, cut_mod χ ha, cut_mod χ hb]
  exact deg_pos χ (mod_pos χ ha) (mod_pos χ hb)

theorem comp_last {a : B →₀ ℝ} (ha : ModLab χ a) (i : B) :
    (Compat χ a (last χ i) ∧ Compat χ (last χ i) a) ↔
      eul χ (dv χ a) (firstRoot χ i) ≤ 0 := by
  have ne : last χ i ≠ a := by
    rintro rfl
    exact (last_lab χ i).2 ha.2
  have d : degree χ (-simpleRoot i) (dv χ a) = max (dv χ a i) 0 :=
    F49.C1Api.fzDC_neg cs χ i (posmem (mod_pos χ ha))
  have c : cut χ (last χ i) = -simpleRoot i := cut_cut χ (negmem (cs := cs) i)
  rw [and_comm, comp_both χ (last_lab χ i).1 ha.1 ne, c, cut_mod χ ha, d,
    mxzero, eul_first]

theorem comp_lasts (i j : B) (ne : last χ i ≠ last χ j) :
    Compat χ (last χ i) (last χ j) := by
  apply (comp_cut χ (last_lab χ i).1 (last_lab χ j).1 ne).mpr
  have c : ∀ k, cut χ (last χ k) = -simpleRoot k := fun k =>
    cut_cut χ (negmem (cs := cs) k)
  have d : degree χ (-simpleRoot i) (-simpleRoot j) = max ((-simpleRoot j) i) 0 :=
    F49.C1Api.fzDC_neg cs χ i (negmem (cs := cs) j)
  have ji : j ≠ i := fun h => ne (congrArg (last χ) h.symm)
  rw [c, c, d, F49.C1Api.neg_simpleRoot_ne ji, max_self]

structure RootData where
  k : Type
  [fieldk : Field k]
  H : Type
  [ringH : Ring H]
  [algH : Algebra k H]
  [finH : Module.Finite k H]
  hered : IsHeredRing H
  root : (B →₀ ℝ) → ModuleCat.{0} H
  finite_root : ∀ x ∈ positiveRoots cs, Module.Finite H (root x)
  indec_root : ∀ x ∈ positiveRoots cs, IndecMod (root x)
  all_root : ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X →
    ∃ x ∈ positiveRoots cs, Nonempty (X ≅ root x)
  simple : ∀ i, IsSimpleModule H (root (simpleRoot i))
  all_simple : ∀ X : ModuleCat.{0} H, IsSimpleModule H X →
    ∃ i, Nonempty (X ≅ root (simpleRoot i))
  dimv : ModuleCat.{0} H → B → ℕ
  dimv_simple : ∀ i, dimv (root (simpleRoot i)) = Pi.single i 1
  add : ∀ (X Y Z : ModuleCat.{0} H), Module.Finite H Y → ∀ (f : X →ₗ[H] Y) (g : Y →ₗ[H] Z),
    Function.Injective f → Function.Surjective g → Function.Exact f g → dimv Y = dimv X + dimv Z
  t : B → ℝ
  t_pos : ∀ i, 0 < t i
  t_sq : ∀ i, t i ^ 2 = (Module.finrank k
    (root (simpleRoot i) ⟶ root (simpleRoot i)) : ℝ)
  ray : ∀ x ∈ positiveRoots cs, ∃ u : ℝ, 0 < u ∧
    ∀ i, (dimv (root x) i : ℝ) * t i = u * x i
  ev : B → B → ℤ
  euler : ∀ (N X P0 P1 : ModuleCat.{0} H), Module.Finite H N → Module.Finite H X →
    Module.Finite H P0 → Module.Finite H P1 → Module.Projective H P0 → Module.Projective H P1 →
    ∀ (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N), Function.Injective f → Function.Surjective g →
      Function.Exact f g →
      (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
        = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * ev i j
  ev_sym : ∀ i j, ((ev i j + ev j i : ℤ) : ℝ)
    = 2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)
  signs : ∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs,
    (ExtZero (root x) (root y) ↔ 0 ≤ eul χ x y) ∧
      (HomZero (root x) (root y) ↔ eul χ x y ≤ 0)

attribute [local instance] RootData.fieldk RootData.ringH RootData.algH RootData.finH

variable {χ}

namespace RootData

variable (d : RootData χ)

theorem dimv_iso {X Y : ModuleCat.{0} d.H} (hy : Module.Finite d.H Y)
    (e : X ≃ₗ[d.H] Y) : d.dimv X = d.dimv Y := by
  let Z := ModuleCat.of d.H (Fin 0 → d.H)
  let g : Y →ₗ[d.H] Z := 0
  have hg : Function.Surjective g := by
    intro z
    exact ⟨0, funext fun i => Fin.elim0 i⟩
  have he : Function.Exact e.toLinearMap g := fun y =>
    ⟨fun _ => e.surjective y, fun _ => rfl⟩
  have hid : Function.Exact (LinearMap.id : Y →ₗ[d.H] Y) g := fun y =>
    ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  exact add_right_cancel ((d.add X Y Z hy e.toLinearMap g e.injective hg he).symm.trans
    (d.add Y Y Z hy LinearMap.id g Function.injective_id hg hid))

theorem root_inj {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs)
    (iso : Nonempty (d.root x ≅ d.root y)) : x = y := by
  obtain ⟨e⟩ := iso
  have eq := d.dimv_iso (d.finite_root _ hy) e.toLinearEquiv
  obtain ⟨u, hu, ex⟩ := d.ray x hx
  obtain ⟨v, hv, ey⟩ := d.ray y hy
  have hxy : u • x = v • y := by
    ext i
    change u * x i = v * y i
    rw [← ex i, ← ey i, eq]
  let G := F16.CoxeterMatrix.geometricForm M
  have norm : ∀ z ∈ positiveRoots cs, G z z = 1 := by
    rintro _ ⟨⟨w, j, rfl⟩, _⟩
    exact F16.Glue.geometricForm_root_self cs w j
  have hs : u * u = v * v := by
    calc
      u * u = G (u • x) (u • x) := by
        rw [map_smul, map_smul, LinearMap.smul_apply, norm x hx]
        simp [smul_eq_mul]
      _ = G (v • y) (v • y) := by rw [hxy]
      _ = v * v := by
        rw [map_smul, map_smul, LinearMap.smul_apply, norm y hy]
        simp [smul_eq_mul]
  have uv : u = v := by
    have z : (u - v) * (u + v) = 0 := by nlinarith only [hs]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (add_pos hu hv).ne')
  rw [← uv] at hxy
  exact smul_right_injective _ hu.ne' hxy

noncomputable def scale (a : B →₀ ℝ) :=
  if ha : ModLab χ a then (d.ray _ (mod_pos χ ha)).choose else (1 : ℝ)

noncomputable def obj (a : B →₀ ℝ) : ModuleCat.{0} d.H :=
  if ModLab χ a then d.root (dv χ a) else ModuleCat.of d.H (Fin 0 → d.H)

theorem obj_eq {a : B →₀ ℝ} (ha : ModLab χ a) : d.obj a = d.root (dv χ a) :=
  if_pos ha

theorem obj_inj {a b : B →₀ ℝ} (ha : ModLab χ a) (hb : ModLab χ b)
    (iso : Nonempty (d.obj a ≅ d.obj b)) : a = b := by
  rw [d.obj_eq ha, d.obj_eq hb] at iso
  exact (mod_bij χ).injOn ha hb (d.root_inj (mod_pos χ ha) (mod_pos χ hb) iso)

theorem obj_all (N : ModuleCat.{0} d.H) (hn : Module.Finite d.H N)
    (ind : IndecMod N) : ∃ a, ModLab χ a ∧ Nonempty (N ≅ d.obj a) := by
  obtain ⟨x, hx, iso⟩ := d.all_root N hn ind
  obtain ⟨a, ha, rfl⟩ := (mod_bij χ).surjOn hx
  refine ⟨a, ha, ?_⟩
  rwa [d.obj_eq ha]

theorem root_soc (i : B) :
    ∃ f : d.root (simpleRoot i) →ₗ[d.H] d.root (firstRoot χ i), Function.Injective f := by
  letI : IsSimpleModule d.H (d.root (simpleRoot i)) := d.simple i
  have hn : ¬HomZero (d.root (simpleRoot i)) (d.root (firstRoot χ i)) := by
    intro hz
    have hi := (d.signs _ (srpos (cs := cs) i) _ (first_pos χ i)).2.mp hz
    rw [eul_first, F16.Glue.simpleRoot_apply_self] at hi
    norm_num at hi
  unfold HomZero at hn
  obtain ⟨f, hf⟩ := not_forall.mp hn
  exact ⟨f, LinearMap.injective_of_ne_zero hf⟩

theorem last_dim [Nonempty B] {a : B →₀ ℝ} (ha : LastLab χ a) :
    ∃ u : ℝ, 0 < u ∧ ∀ i, (d.dimv (d.root (firstRoot χ (node χ a))) i : ℝ) * d.t i =
      -(u * dv χ a i) := by
  obtain ⟨u, hu, eq⟩ := d.ray _ (first_pos χ (node χ a))
  refine ⟨u, hu, fun i => ?_⟩
  have t := eq i
  have fr : firstRoot χ (node χ a) = -(dv χ a) := by
    rw [first_dv, last_node χ ha]
  exact t.trans (by rw [fr, Finsupp.neg_apply, mul_neg])

section Decomposition

variable (h : RootData χ)

theorem finite_sub {X Y : ModuleCat.{0} h.H} (f : X →ₗ[h.H] Y)
    (hf : Function.Injective f) (hy : Module.Finite h.H Y) : Module.Finite h.H X := by
  letI : Module.Finite h.H Y := hy
  letI : Module.Finite h.k Y := Module.Finite.trans h.H Y
  letI : IsNoetherian h.H Y := isNoetherian_of_tower h.k inferInstance
  exact Module.Finite.of_injective f hf

theorem smaller_sub {X : ModuleCat.{0} h.H} (hx : Module.Finite h.H X)
    (S : Submodule h.H X) (hs : S ≠ ⊤) :
    Module.finrank h.k (ModuleCat.of h.H S) < Module.finrank h.k X := by
  let Y := ModuleCat.of h.H S
  let i : Y →ₗ[h.H] X := S.subtype
  letI : Module.Finite h.H X := hx
  letI : Module.Finite h.H Y := finite_sub h i S.subtype_injective hx
  letI : Module.Finite h.k X := Module.Finite.trans h.H X
  letI : Module.Finite h.k Y := Module.Finite.trans h.H Y
  have hi : Function.Injective (i.restrictScalars h.k) := S.subtype_injective
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi)
  intro eq
  have sur : Function.Surjective i :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  exact hs ((Submodule.range_subtype S).symm.trans (LinearMap.range_eq_top.mpr sur))

theorem finite_ind (P : ModuleCat.{0} h.H → Prop)
    (step : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      (∀ S : Submodule h.H X, S ≠ ⊤ → P (ModuleCat.of h.H S)) → P X) :
    ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → P X := by
  suffices aux : ∀ n : ℕ, ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X →
      Module.finrank h.k X = n → P X from fun X hx => aux _ X hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hx hn
    apply step X hx
    intro S hs
    exact ih _ ((smaller_sub h hx S hs).trans_eq hn) _
      (finite_sub h (X := ModuleCat.of h.H S) S.subtype S.subtype_injective hx) rfl

theorem module_induction (P : ModuleCat.{0} h.H → Prop)
    (zero : ∀ X : ModuleCat.{0} h.H, Subsingleton X → P X)
    (one : ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → IndecMod X → P X)
    (prod : ∀ X Y Z : ModuleCat.{0} h.H, Module.Finite h.H X → Module.Finite h.H Y →
      Module.Finite h.H Z → (X ≃ₗ[h.H] Y × Z) → P Y → P Z → P X) :
    ∀ X : ModuleCat.{0} h.H, Module.Finite h.H X → P X := by
  apply finite_ind h P
  intro X hx ih
  rcases subsingleton_or_nontrivial X with h0 | hn
  · exact zero X h0
  by_cases he : ∀ p q : Submodule h.H X, IsCompl p q → p = ⊥ ∨ q = ⊥
  · exact one X hx ⟨hn, he⟩
  obtain ⟨p, hp⟩ := not_forall.mp he
  obtain ⟨q, hq⟩ := not_forall.mp hp
  obtain ⟨hc, hz⟩ := not_imp.mp hq
  have ptop : p ≠ ⊤ := by
    intro eq
    apply hz
    exact Or.inr (by simpa [eq] using hc.disjoint.eq_bot)
  have qtop : q ≠ ⊤ := by
    intro eq
    apply hz
    exact Or.inl (by simpa [eq] using hc.disjoint.eq_bot)
  exact prod X (ModuleCat.of h.H p) (ModuleCat.of h.H q) hx
    (finite_sub h (X := ModuleCat.of h.H p) p.subtype p.subtype_injective hx)
    (finite_sub h (X := ModuleCat.of h.H q) q.subtype q.subtype_injective hx)
    (Submodule.prodEquivOfIsCompl p q hc).symm (ih p ptop) (ih q qtop)

end Decomposition

section Additive

open P6P34.Dictionary (lifts_of_ext)

variable {H : Type} [Ring H] {N Y Z A G : ModuleCat.{0} H}

theorem source_retract (e : ExtZero N A) (s : Y →ₗ[H] N) (p : N →ₗ[H] Y)
    (ps : ∀ y, p (s y) = y) : ExtZero Y A := by
  intro E i q hi hq he
  obtain ⟨u, hu⟩ := lifts_of_ext e hi hq he p
  exact ⟨u.comp s, LinearMap.ext fun y => (hu _).trans (ps y)⟩

theorem hom_pull (z : HomZero G N) (f : Y →ₗ[H] N) (hf : Function.Injective f) :
    HomZero G Y := by
  intro g
  exact LinearMap.ext fun x =>
    hf ((DFunLike.congr_fun (z (f.comp g)) x).trans (map_zero f).symm)

theorem test_equiv (e : N ≃ₗ[H] Y) (t : ExtZero Y A ↔ HomZero G Y) :
    ExtZero N A ↔ HomZero G N := by
  constructor
  · intro h
    exact hom_pull (t.mp (source_retract h e.symm.toLinearMap e.toLinearMap e.apply_symm_apply))
      e.toLinearMap e.injective
  · intro h
    exact source_retract (t.mpr (hom_pull h e.symm.toLinearMap e.symm.injective))
      e.toLinearMap e.symm.toLinearMap e.symm_apply_apply

theorem test_prod (e : N ≃ₗ[H] Y × Z)
    (ty : ExtZero Y A ↔ HomZero G Y) (tz : ExtZero Z A ↔ HomZero G Z) :
    ExtZero N A ↔ HomZero G N := by
  let l : Y →ₗ[H] N := e.symm.toLinearMap.comp (LinearMap.inl H Y Z)
  let r : Z →ₗ[H] N := e.symm.toLinearMap.comp (LinearMap.inr H Y Z)
  let p : N →ₗ[H] Y := (LinearMap.fst H Y Z).comp e.toLinearMap
  let q : N →ₗ[H] Z := (LinearMap.snd H Y Z).comp e.toLinearMap
  have pl : ∀ y, p (l y) = y := fun y => congrArg Prod.fst (e.apply_symm_apply (y, 0))
  have qr : ∀ z, q (r z) = z := fun z => congrArg Prod.snd (e.apply_symm_apply (0, z))
  constructor
  · intro ex g
    have hy := ty.mp (source_retract ex l p pl) (p.comp g)
    have hz := tz.mp (source_retract ex r q qr) (q.comp g)
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (g x) = e 0
    rw [map_zero]
    exact Prod.ext (DFunLike.congr_fun hy x) (DFunLike.congr_fun hz x)
  · intro ho E i v hi hv he
    have hl : Function.Injective l := Function.LeftInverse.injective pl
    have hr : Function.Injective r := Function.LeftInverse.injective qr
    obtain ⟨u, hu⟩ := lifts_of_ext (ty.mpr (hom_pull ho l hl)) hi hv he l
    obtain ⟨w, hw⟩ := lifts_of_ext (tz.mpr (hom_pull ho r hr)) hi hv he r
    refine ⟨(u.coprod w).comp e.toLinearMap, LinearMap.ext ?_⟩
    intro x
    change v (u (e x).1 + w (e x).2) = x
    rw [map_add, hu, hw]
    change e.symm ((e x).1, 0) + e.symm (0, (e x).2) = x
    rw [← map_add, show ((e x).1, (0 : Z)) + ((0 : Y), (e x).2) = e x
      from Prod.ext (add_zero _) (zero_add _), e.symm_apply_apply]

end Additive

theorem test_all (A G : ModuleCat.{0} d.H)
    (test : ∀ x ∈ positiveRoots cs, ExtZero (d.root x) A ↔ HomZero G (d.root x)) :
    ∀ N : ModuleCat.{0} d.H, Module.Finite d.H N → (ExtZero N A ↔ HomZero G N) := by
  apply module_induction d (fun N => ExtZero N A ↔ HomZero G N)
  · intro X hz
    letI : Subsingleton X := hz
    refine ⟨fun _ _ => LinearMap.ext (fun _ => Subsingleton.elim _ _), ?_⟩
    intro _ E i p hi hp he
    refine ⟨0, LinearMap.ext (fun _ => Subsingleton.elim _ _)⟩
  · intro X hx ix
    obtain ⟨x, hx', ⟨e⟩⟩ := d.all_root X hx ix
    exact test_equiv e.toLinearEquiv (test x hx')
  · exact fun _ _ _ _ _ _ e ty tz => test_prod e ty tz

theorem first_injective (i : B) : Module.Injective d.H (d.root (firstRoot χ i)) := by
  let G := ModuleCat.of d.H (Fin 0 → d.H)
  letI : Subsingleton G := by
    change Subsingleton (Fin 0 → d.H)
    infer_instance
  have zero : ∀ N : ModuleCat.{0} d.H, HomZero G N := by
    intro N f
    exact LinearMap.ext fun x => (congrArg f (Subsingleton.elim x 0)).trans (map_zero f)
  have t : ∀ x ∈ positiveRoots cs,
      ExtZero (d.root x) (d.root (firstRoot χ i)) ↔ HomZero G (d.root x) := by
    intro x hx
    refine ⟨fun _ => zero _, fun _ => (d.signs x hx _ (first_pos χ i)).1.mpr ?_⟩
    rw [eul_first]
    exact hx.2 i
  apply Module.Baer.injective
  intro J g
  let L : Submodule d.H d.H := J
  let X := ModuleCat.of d.H (d.H ⧸ L)
  let Y := ModuleCat.of d.H d.H
  let K := ModuleCat.of d.H L
  let j : K →ₗ[d.H] Y := L.subtype
  let p : Y →ₗ[d.H] X := L.mkQ
  have fx : Module.Finite d.H X := Module.Finite.of_surjective L.mkQ L.mkQ_surjective
  have ex := (d.test_all _ G t X fx).mpr (zero X)
  have hes : Function.Exact j p := LinearMap.exact_subtype_mkQ L
  obtain ⟨u, hu⟩ := P6P34.Dictionary.extends_of_ext ex (i := j) L.subtype_injective
    (p := p) L.mkQ_surjective hes g
  exact ⟨u, fun x hx => hu ⟨x, hx⟩⟩

theorem translate {a b : B →₀ ℝ} (ha : ModLab χ a) (hb : ModLab χ b)
    (ab : Rphi χ a = b) (N : ModuleCat.{0} d.H) (hn : Module.Finite d.H N) :
    ExtZero N (d.obj b) ↔ HomZero (d.obj a) N := by
  rw [d.obj_eq ha, d.obj_eq hb]
  refine d.test_all _ _ ?_ N hn
  intro x hx
  rw [(d.signs x hx _ (mod_pos χ hb)).1, (d.signs _ (mod_pos χ ha) x hx).2,
    ← ab, rot_dv χ ha, eul_cox, neg_nonneg]

theorem first_inj {b : B →₀ ℝ} (hb : ModLab χ b)
    (pre : ¬ ∃ a, ModLab χ a ∧ Rphi χ a = b) : Module.Injective d.H (d.obj b) := by
  obtain ⟨i, rfl⟩ := (first_iff χ hb).mp pre
  rw [d.obj_eq hb]
  exact d.first_injective i

theorem paired {a b : B →₀ ℝ} (ha : ModLab χ a) (hb : ModLab χ b) (ne : a ≠ b) :
    (Compat χ a b ∧ Compat χ b a) ↔
      ExtZero (d.obj a) (d.obj b) ∧ ExtZero (d.obj b) (d.obj a) := by
  rw [d.obj_eq ha, d.obj_eq hb, (d.signs _ (mod_pos χ ha) _ (mod_pos χ hb)).1,
    (d.signs _ (mod_pos χ hb) _ (mod_pos χ ha)).1]
  exact comp_modules χ ha hb ne

theorem paired_last [Nonempty B] {a b : B →₀ ℝ} (ha : ModLab χ a) (hb : LastLab χ b) :
    (Compat χ a b ∧ Compat χ b a) ↔ HomZero (d.obj a) (d.root (firstRoot χ (node χ b))) := by
  obtain ⟨i, rfl⟩ := (last_iff χ).mp hb
  rw [d.obj_eq ha, node_last, (d.signs _ (mod_pos χ ha) _ (first_pos χ i)).2]
  exact comp_last χ ha i

noncomputable def model [Nonempty B] : HerdModel χ where
  k := d.k
  H := d.H
  hered := d.hered
  Mo := d.obj
  fin_Mo := fun a ha => by rw [d.obj_eq ha]; exact d.finite_root _ (mod_pos χ ha)
  indec_Mo := fun a ha => by rw [d.obj_eq ha]; exact d.indec_root _ (mod_pos χ ha)
  inj_Mo := fun _ _ ha hb => d.obj_inj ha hb
  all_Mo := d.obj_all
  S := fun i => d.root (simpleRoot i)
  simple_S := d.simple
  inj_S := fun i j iso => Finsupp.single_left_injective one_ne_zero
    (d.root_inj (srpos (cs := cs) i) (srpos (cs := cs) j) iso)
  all_S := d.all_simple
  dimv := d.dimv
  dimv_S := d.dimv_simple
  dimv_add := d.add
  t := d.t
  t_pos := d.t_pos
  t_sq := d.t_sq
  lam := d.scale
  lam_pos := fun a ha => by
    rw [scale, dif_pos ha]
    exact (d.ray _ (mod_pos χ ha)).choose_spec.1
  dimv_Mo := fun a ha => by
    rw [d.obj_eq ha, scale, dif_pos ha]
    exact (d.ray _ (mod_pos χ ha)).choose_spec.2
  ev := d.ev
  euler := d.euler
  ev_sym := d.ev_sym
  Inj := fun i => d.root (firstRoot χ i)
  fin_Inj := fun i => d.finite_root _ (first_pos χ i)
  injective_Inj := d.first_injective
  indec_Inj := fun i => d.indec_root _ (first_pos χ i)
  soc_Inj := d.root_soc
  node := node χ
  node_bij := node_bij χ
  dimv_Inj := fun _ ha => d.last_dim ha
  translate := fun _ _ ha hb eq => d.translate ha hb eq
  injective_of_first := fun _ hb => d.first_inj hb
  rigid := fun a ha => by
    rw [d.obj_eq ha]
    exact (d.signs _ (mod_pos χ ha) _ (mod_pos χ ha)).1.mpr (deg_self χ (mod_pos χ ha))
  compat_mod := fun _ _ ha hb => d.paired ha hb
  compat_last := fun _ _ ha hb => d.paired_last ha hb
  compat_lasts := by
    intro a b ha hb ne
    obtain ⟨i, rfl⟩ := (last_iff χ).mp ha
    obtain ⟨j, rfl⟩ := (last_iff χ).mp hb
    exact comp_lasts χ i j ne

include d in
theorem realize [Nonempty B] : ∃ h : HerdModel χ, PROP34 h :=
  ⟨d.model, P6P34.on_every_model d.model⟩

theorem finite_sub_bridge [Nonempty B] {X Y : ModuleCat.{0} d.H} (f : X →ₗ[d.H] Y)
    (hf : Function.Injective f) (hy : Module.Finite d.H Y) :
    P6P34.Alternating.RootData.finite_sub d f hf hy = P6P34.Dictionary.finite_sub d.model f hf hy := rfl

theorem smaller_sub_bridge [Nonempty B] {X : ModuleCat.{0} d.H} (hx : Module.Finite d.H X)
    (S : Submodule d.H X) (hs : S ≠ ⊤) :
    P6P34.Alternating.RootData.smaller_sub d hx S hs = P6P34.Dictionary.smaller_sub d.model hx S hs := rfl

theorem finite_ind_bridge [Nonempty B] (P : ModuleCat.{0} d.H → Prop)
    (step : ∀ X : ModuleCat.{0} d.H, Module.Finite d.H X →
      (∀ S : Submodule d.H X, S ≠ ⊤ → P (ModuleCat.of d.H S)) → P X) :
    P6P34.Alternating.RootData.finite_ind d P step = P6P34.Dictionary.finite_ind d.model P step := rfl

theorem module_induction_bridge [Nonempty B] (P : ModuleCat.{0} d.H → Prop)
    (zero : ∀ X : ModuleCat.{0} d.H, Subsingleton X → P X)
    (one : ∀ X : ModuleCat.{0} d.H, Module.Finite d.H X → IndecMod X → P X)
    (prod : ∀ X Y Z : ModuleCat.{0} d.H, Module.Finite d.H X → Module.Finite d.H Y →
      Module.Finite d.H Z → (X ≃ₗ[d.H] Y × Z) → P Y → P Z → P X) :
    P6P34.Alternating.RootData.module_induction d P zero one prod
      = P6P34.Dictionary.module_induction d.model P zero one prod := rfl

end RootData

/-- This construction goal is separate from the citation list. -/
def BuildRootData : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M →
    ∀ χ : Bicolouring cs, Nonempty (RootData χ)

theorem model_exists_of_build (r : BuildRootData) : HERD := by
  intro B W _ _ M _ _ cs hi hc χ
  letI : Nonempty B := hi.1
  obtain ⟨d⟩ := r B W M cs hi hc χ
  exact ⟨d.model⟩

theorem dictionary_exists_of_build (r : BuildRootData) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
      [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M →
      ∀ χ : Bicolouring cs, ∃ h : HerdModel χ, PROP34 h := by
  intro B W _ _ M _ _ cs hi hc χ
  letI : Nonempty B := hi.1
  obtain ⟨d⟩ := r B W M cs hi hc χ
  exact d.realize

end P6P34.Alternating

namespace P6P34.Alternating.RankOne

open F1 F16 P6V P6HLAY
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

noncomputable def line : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ

theorem simple_line : IsSimpleModule ℂ line := by
  change IsSimpleModule ℂ ℂ
  infer_instance

theorem finite_line : Module.Finite ℂ line := by
  change Module.Finite ℂ ℂ
  infer_instance

theorem dim_line : Module.finrank ℂ line = 1 := CommSemiring.finrank_self ℂ

theorem simple_indec {X : ModuleCat.{0} ℂ} (sim : IsSimpleModule ℂ X) : IndecMod X := by
  letI : IsSimpleModule ℂ X := sim
  refine ⟨IsSimpleModule.nontrivial ℂ X, ?_⟩
  intro p q hpq
  rcases eq_bot_or_eq_top p with eq | eq
  · exact Or.inl eq
  · exact Or.inr (by simpa [eq] using hpq.disjoint.eq_bot)

theorem iso_line {X : ModuleCat.{0} ℂ} (ind : IndecMod X) : Nonempty (X ≅ line) := by
  letI : Nontrivial X := ind.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let f : ℂ →ₗ[ℂ] X := LinearMap.toSpanSingleton ℂ X x
  have nf : f ≠ 0 := by
    intro eq
    have h1 : f 1 = x := one_smul _ _
    exact hx (h1.symm.trans (DFunLike.congr_fun eq 1))
  have hf : Function.Injective f := LinearMap.injective_of_ne_zero nf
  obtain ⟨Q, hq⟩ := (LinearMap.range f).exists_isCompl
  have eq := (ind.2 _ _ hq).resolve_left (fun hz => nf (LinearMap.range_eq_bot.mp hz))
  have sf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    simpa [eq] using hq.codisjoint.eq_top
  let e := (LinearEquiv.ofBijective f ⟨hf, sf⟩).symm
  exact ⟨e.toModuleIso⟩

theorem hom_dim (X Y : ModuleCat.{0} ℂ) (hx : Module.Finite ℂ X) (hy : Module.Finite ℂ Y) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ X * Module.finrank ℂ Y := by
  letI : Module.Finite ℂ X := hx
  letI : Module.Finite ℂ Y := hy
  let e : (X ⟶ Y) ≃ₗ[ℂ] (X →ₗ[ℂ] Y) := ModuleCat.homLinearEquiv
  exact e.finrank_eq.trans (Module.finrank_linearMap ℂ ℂ X Y)

theorem exact_dim {X Y Z : ModuleCat.{0} ℂ} (hy : Module.Finite ℂ Y)
    {i : X →ₗ[ℂ] Y} {p : Y →ₗ[ℂ] Z} (hi : Function.Injective i)
    (hp : Function.Surjective p) (he : Function.Exact i p) :
    Module.finrank ℂ Y = Module.finrank ℂ X + Module.finrank ℂ Z := by
  letI : Module.Finite ℂ Y := hy
  have h := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, he.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hi] at h
  exact h.symm.trans (add_comm _ _)

theorem one_root (i : B) (hu : ∀ j : B, j = i) {x : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) : x = simpleRoot i := by
  rcases (F16.RkModel.mem_aPos_iff cs i hu x).mp (posmem hx) with e | e
  · exact e
  · exact (F16.RkModel.not_nonneg_neg i (e ▸ hx.2)).elim

theorem one_eul (χ : Bicolouring cs) (i : B) (hu : ∀ j : B, j = i)
    {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs) :
    eul χ x y = 1 := by
  have eq : y = firstRoot χ i :=
    (one_root i hu hy).trans (one_root i hu (first_pos χ i)).symm
  rw [eq, eul_first, one_root i hu hx, F16.Glue.simpleRoot_apply_self]

noncomputable def data (χ : Bicolouring cs) (i : B) (hu : ∀ j : B, j = i) : RootData χ where
  k := ℂ
  H := ℂ
  hered := by
    intro P _ _ _ Q
    exact Module.projective_of_isSemisimpleRing ℂ Q
  root := fun _ => line
  finite_root := fun _ _ => finite_line
  indec_root := fun _ _ => simple_indec simple_line
  all_root := fun _ _ ind => ⟨simpleRoot i, srpos (cs := cs) i, iso_line ind⟩
  simple := fun _ => simple_line
  all_simple := fun _ sim => ⟨i, iso_line (simple_indec sim)⟩
  dimv := fun X _ => Module.finrank ℂ X
  dimv_simple := by
    intro j
    funext a
    rw [hu a, hu j]
    first
    | exact dim_line.trans (Pi.single_eq_same _ _).symm
    | (rw [dim_line]; simp)
    | simp [dim_line]
  add := by
    intro X Y Z hy f g hf hg he
    funext a
    exact exact_dim hy hf hg he
  t := fun _ => 1
  t_pos := fun _ => one_pos
  t_sq := by
    intro j
    rw [hom_dim line line finite_line finite_line, dim_line]
    norm_num
  ray := by
    intro x hx
    refine ⟨1, one_pos, ?_⟩
    intro j
    rw [one_root i hu hx, hu j, F16.Glue.simpleRoot_apply_self, dim_line]
    norm_num
  ev := fun _ _ => 1
  euler := by
    intro N X P₀ P₁ fn fx f₀ f₁ p₀ p₁ f g hf hg he
    rw [hom_dim P₀ X f₀ fx, hom_dim P₁ X f₁ fx, exact_dim f₀ hf hg he]
    rw [Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single i]
      · push_cast
        ring
      · intro j hj
        exact (hj (hu j)).elim
    · intro j hj
      exact (hj (hu j)).elim
  ev_sym := by
    intro a b
    rw [hu a, hu b, F16.Glue.geometricForm_simpleRoot_self]
    norm_num
  signs := by
    intro x hx y hy
    rw [one_eul χ i hu hx hy]
    constructor
    · exact ⟨fun _ => zero_le_one,
        fun _ => P6P34.Dictionary.extZero_injective line line
          (Module.injective_of_isSemisimpleRing ℂ line)⟩
    · constructor
      · intro z
        have eq : (1 : ℂ) = 0 := DFunLike.congr_fun (z LinearMap.id) (1 : ℂ)
        exact (one_ne_zero eq).elim
      · intro h
        exact (not_le.mpr one_pos h).elim

theorem model (χ : Bicolouring cs) (hr : Fintype.card B = 1) :
    ∃ h : HerdModel χ, PROP34 h := by
  obtain ⟨i, hu⟩ := Fintype.card_eq_one_iff.mp hr
  letI : Nonempty B := ⟨i⟩
  exact (data χ i hu).realize

end P6P34.Alternating.RankOne

namespace P6P34.Alternating

open F1 F16 P6V P6HLAY

/-- The remaining general construction in the rank range of the paper. -/
def BuildHigher : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M →
    2 ≤ Fintype.card B → ∀ χ : Bicolouring cs, Nonempty (RootData χ)

theorem all_ranks (r : BuildHigher) : BuildRootData := by
  intro B W _ _ M _ _ cs hi hc χ
  letI : Nonempty B := hi.1
  have hn : 0 < Fintype.card B := Fintype.card_pos
  by_cases h : Fintype.card B = 1
  · obtain ⟨i, hu⟩ := Fintype.card_eq_one_iff.mp h
    exact ⟨RankOne.data χ i hu⟩
  · exact r B W M cs hi hc (by omega) χ

theorem exists_dictionary_of_higher (r : BuildHigher) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
      [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M →
      ∀ χ : Bicolouring cs, ∃ h : HerdModel χ, PROP34 h :=
  dictionary_exists_of_build (all_ranks r)

end P6P34.Alternating
end

section

namespace P6SCALE

open F36.Cryst

variable {B W : Type} [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Γ" => F36.coxeterGraph M
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

noncomputable def ratio (M : CoxeterMatrix B) (i j : B) :=
  2 * Real.cos (Real.pi / M i j)

private theorem edge_ratio (hc : P6V.IsCryst M) {i j : B} (h : (F36.coxeterGraph M).Adj i j) :
    0 < ratio M i j ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ 3 ∧ ratio M i j ^ 2 = (p : ℝ) := by
  obtain ⟨ne, h2⟩ := F36.Glue.coxeterGraph_adj_iff.mp h
  obtain ⟨hp, k, hk, hkr⟩ := label_facts ((hc i j ne).resolve_left h2)
  refine ⟨hp, ?_⟩
  unfold ratio
  rw [pow_two, hkr]
  rcases hk with rfl | rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

private theorem degree_at (hc : P6V.IsCryst M) (i : B) :
    ∃ d : ℕ, len Γ (ratio M) i ^ 2 = (d : ℝ) := by
  suffices ∀ n : ℕ, ∀ x : B, (F36.coxeterGraph M).dist (root Γ x) x = n →
      ∃ d : ℕ, len Γ (ratio M) x ^ 2 = (d : ℝ) from this _ i rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    refine ⟨1, ?_⟩
    unfold len
    rw [hx]
    norm_num [lenAux]
  | succ n ih =>
    intro x hx
    have ne : root Γ x ≠ x := by
      intro h
      rw [h, SimpleGraph.dist_self] at hx
      omega
    obtain ⟨adj, hd⟩ := par_spec ne
    obtain ⟨p, _, _, hp⟩ := (edge_ratio hc adj).2
    obtain ⟨d, ed⟩ := ih (par Γ x) (by rw [root_eq adj.reachable]; omega)
    exact ⟨p * d, by rw [len_step _ ne, mul_pow, hp, ed, Nat.cast_mul]⟩

def euler (χ : F16.Bicolouring cs) (d : B → ℕ) (i j : B) : ℤ :=
  if i = j then d i
  else if M i j = 2 then 0
  else if χ.colour i then 0 else -(max (d i) (d j) : ℕ)

private theorem child (hc : P6V.IsCryst M) {t : B → ℝ} {d : B → ℕ}
    (hd : ∀ i, t i ^ 2 = (d i : ℝ)) {i j : B} (adj : (F36.coxeterGraph M).Adj i j)
    (he : t j = ratio M i j * t i) :
    d i ∣ d j ∧ d i ≤ d j ∧
    2 * t i * t j * G (α i) (α j) = -(d j : ℝ) := by
  obtain ⟨p, hp, _, ep⟩ := (edge_ratio hc adj).2
  have eq : d j = d i * p := by
    have h : (d j : ℝ) = ((d i * p : ℕ) : ℝ) := by
      rw [← hd j, he, mul_pow, ep, hd i, Nat.cast_mul, mul_comm]
    exact_mod_cast h
  refine ⟨⟨p, eq⟩, by rw [eq]; exact Nat.le_mul_of_pos_right _ hp, ?_⟩
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, ← hd j, he]
  unfold ratio
  ring

theorem unitProof_P6SCALE (χ : F16.Bicolouring cs) (hc : P6V.IsCryst M) :
    ∃ (d : B → ℕ) (t : B → ℝ), (∀ i, 0 < t i) ∧ (∀ i, t i ^ 2 = (d i : ℝ)) ∧
      (∀ i j, (F36.coxeterGraph M).Adj i j → d i ∣ d j ∨ d j ∣ d i) ∧
      ∀ i j, ((euler χ d i j + euler χ d j i : ℤ) : ℝ)
        = 2 * t i * t j * G (α i) (α j) := by
  let t := len Γ (ratio M)
  choose d hd using degree_at hc
  have hp : ∀ i, 0 < t i := len_pos _ (fun _ _ h => (edge_ratio hc h).1)
  have col : ∀ i j, (F36.coxeterGraph M).Adj i j → χ.colour i ≠ χ.colour j :=
    fun _ _ h => F16.Glue.colour_ne_of_adj χ h
  have forest := F36.Glue.coxeterGraph_isAcyclic cs
  have aux : ∀ i j, (F36.coxeterGraph M).Adj i j →
      (d i ∣ d j ∨ d j ∣ d i) ∧
      2 * t i * t j * G (α i) (α j) = -((max (d i) (d j) : ℕ) : ℝ) := by
    intro i j h
    rcases adj_dist χ.colour col (root_reach i) h with hh | hh
    · have e := len_edge forest (ratio M) h (by rw [← root_eq h.reachable]; exact hh.symm)
      obtain ⟨div, le, eq⟩ := child hc hd h e
      exact ⟨Or.inl div, by rw [max_eq_right le]; exact eq⟩
    · have e := len_edge forest (ratio M) h.symm hh.symm
      obtain ⟨div, le, eq⟩ := child hc hd h.symm e
      refine ⟨Or.inr div, ?_⟩
      rw [max_eq_left le, F16.Glue.geometricForm_comm]
      convert eq using 1
      unfold t
      ring
  refine ⟨d, t, hp, hd, fun i j h => (aux i j h).1, ?_⟩
  intro i j
  by_cases he : i = j
  · subst j
    simp only [euler, if_true, F16.Glue.geometricForm_simpleRoot_simpleRoot, M.diagonal,
      Nat.cast_one, div_one, Real.cos_pi, neg_neg, mul_one, Int.cast_add, Int.cast_natCast]
    rw [← show t i ^ 2 = (d i : ℝ) from hd i]
    ring
  by_cases hn : M i j = 2
  · simp [euler, he, Ne.symm he, M.symmetric j i, hn,
      F16.Glue.geometricForm_simpleRoot_simpleRoot, Real.cos_pi_div_two]
  have h : (F36.coxeterGraph M).Adj i j := F36.Glue.coxeterGraph_adj_iff.mpr ⟨he, hn⟩
  rw [(aux i j h).2]
  have neq := col i j h
  cases h1 : χ.colour i <;> cases h2 : χ.colour j <;>
    simp [euler, he, Ne.symm he, M.symmetric j i, hn, h1, h2, max_comm (d j) (d i)] at neq ⊢

end P6SCALE
end

namespace P6RAY

open F16 Classical
variable {B W : Type} [DecidableEq B] [Group W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "α" => F16.simpleRoot
local notation "G" => F16.CoxeterMatrix.geometricForm M

noncomputable def Lattice (t : B → ℝ) : AddSubgroup (B →₀ ℝ) :=
  AddSubgroup.closure (Set.range fun j => t j • α j)

def Integral (M : CoxeterMatrix B) (t : B → ℝ) : Prop :=
  ∀ i j, ∃ k : ℤ, 2 * t i * F16.CoxeterMatrix.geometricForm M (α i) (α j) =
    (k : ℝ) * t j

def OnRay (t : B → ℝ) (x : B →₀ ℝ) (u : ℝ) (n : B → ℕ) : Prop :=
  ∀ i, (n i : ℝ) * t i = u * x i

def Primitive (t : B → ℝ) (x : B →₀ ℝ) (u : ℝ) (n : B → ℕ) : Prop :=
  0 < u ∧ OnRay t x u n ∧
  ∀ v : ℝ, 0 < v → ∀ m : B → ℕ, OnRay t x v m →
    ∃ k : ℕ, 0 < k ∧ v = (k : ℝ) * u ∧ ∀ i, m i = k * n i

theorem divides (χ : Bicolouring cs) (d : B → ℕ) (hp : ∀ i, 0 < d i)
    (ha : ∀ i j, (F36.coxeterGraph M).Adj i j → d i ∣ d j ∨ d j ∣ d i)
    (i j : B) :
    (d i : ℤ) ∣ P6SCALE.euler χ d i j ∧ (d j : ℤ) ∣ P6SCALE.euler χ d i j := by
  by_cases he : i = j
  · subst j
    simp [P6SCALE.euler]
  by_cases hn : M i j = 2
  · simp [P6SCALE.euler, he, hn]
  have h := ha i j (F36.Glue.coxeterGraph_adj_iff.mpr ⟨he, hn⟩)
  have hdiv : d i ∣ max (d i) (d j) ∧ d j ∣ max (d i) (d j) := by
    rcases h with h | h
    · rw [max_eq_right (Nat.le_of_dvd (hp j) h)]
      exact ⟨h, dvd_refl _⟩
    · rw [max_eq_left (Nat.le_of_dvd (hp i) h)]
      exact ⟨dvd_refl _, h⟩
  cases hcol : χ.colour i
  · simp only [P6SCALE.euler, he, hn, hcol, ite_false, Bool.false_eq_true, dvd_neg]
    exact_mod_cast hdiv
  · simp [P6SCALE.euler, he, hn, hcol]

theorem cartan_integral (χ : Bicolouring cs) {d : B → ℕ} {t : B → ℝ}
    (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (ha : ∀ i j, (F36.coxeterGraph M).Adj i j → d i ∣ d j ∨ d j ∣ d i)
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j)) :
    Integral M t := by
  intro i j
  have hp (b : B) : 0 < d b := by
    have h : 0 < (d b : ℝ) := by rw [← hs b]; exact pow_pos (ht b) _
    exact_mod_cast h
  obtain ⟨k, hk⟩ := dvd_add (divides χ d hp ha i j).2 (divides χ d hp ha j i).1
  refine ⟨k, ?_⟩
  have e := he i j
  rw [hk, Int.cast_mul, Int.cast_natCast, ← hs j] at e
  apply mul_right_cancel₀ (ht j).ne'
  linear_combination -e

theorem coordinates {t : B → ℝ} {v : B →₀ ℝ} (hv : v ∈ Lattice t) :
    ∀ i, ∃ z : ℤ, v i = z * t i := by
  unfold Lattice at hv
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro i
    by_cases h : j = i
    · subst j
      exact ⟨1, by simp [simpleRoot]⟩
    · exact ⟨0, by simp [simpleRoot, h]⟩
  | zero => intro i; exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a+b, by rw [Finsupp.add_apply, ha, hb]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by rw [Finsupp.neg_apply, ha]; push_cast; ring⟩

theorem lattice_of_coordinates [Fintype B] {t : B → ℝ} {v : B →₀ ℝ}
    (hv : ∀ i, ∃ z : ℤ, v i = z * t i) : v ∈ Lattice t := by
  have eq : (∑ i : B, v i • α i) = v := by
    simpa only [simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one] using
      Finsupp.univ_sum_single v
  rw [← eq]
  apply AddSubgroup.sum_mem
  intro i _
  obtain ⟨z, hz⟩ := hv i
  have hi : t i • α i ∈ Lattice t := AddSubgroup.subset_closure ⟨i, rfl⟩
  rw [hz, mul_smul, Int.cast_smul_eq_zsmul]
  exact (Lattice t).zsmul_mem hi z

theorem stable (cs : CoxeterSystem M W) {t : B → ℝ} (hint : Integral M t)
    (g : W) {v : B →₀ ℝ} (hv : v ∈ Lattice t) : ρ cs g v ∈ Lattice t :=
  F36.Cryst.crystLattice cs t hint g v hv

theorem vector_on_ray (cs : CoxeterSystem M W) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hint : Integral M t) (g : W) (j : B) {x : B →₀ ℝ} (hx : ρ cs g (α j) = x)
    (hpos : IsNonneg x) : ∃ n : B → ℕ, OnRay t x (t j) n := by
  have hgen : t j • α j ∈ Lattice t := AddSubgroup.subset_closure ⟨j, rfl⟩
  have h := stable cs hint g hgen
  rw [map_smul, hx] at h
  have hc (i : B) : ∃ m : ℕ, (m : ℝ) * t i = t j * x i := by
    obtain ⟨z, hz⟩ := coordinates h i
    rw [Finsupp.smul_apply, smul_eq_mul] at hz
    have hz0 : 0 ≤ (z : ℝ) := (mul_nonneg_iff_of_pos_right (ht i)).mp
      (hz ▸ mul_nonneg (ht j).le (hpos i) : 0 ≤ (z : ℝ) * t i)
    have hz' : 0 ≤ z := by exact_mod_cast hz0
    exact ⟨z.toNat, by rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hz', hz]⟩
  choose n hn using hc
  exact ⟨n, hn⟩

theorem ray_multiple [Fintype B] (cs : CoxeterSystem M W) {t : B → ℝ}
    (ht : ∀ i, 0 < t i) (hint : Integral M t) (g : W) (j : B) {x : B →₀ ℝ}
    (hx : ρ cs g (α j) = x) {n : B → ℕ} (hn : OnRay t x (t j) n) :
    Primitive t x (t j) n := by
  refine ⟨ht j, hn, ?_⟩
  intro v hv m hm
  have h : v • x ∈ Lattice t := by
    apply lattice_of_coordinates
    intro i
    exact ⟨(m i : ℤ), by rw [Finsupp.smul_apply, smul_eq_mul, Int.cast_natCast, hm i]⟩
  have h' := stable cs hint g⁻¹ h
  rw [map_smul, ← hx, ← Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
    Glue.geometricRepresentation_one_apply] at h'
  obtain ⟨z, hz⟩ := coordinates h' j
  rw [Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self, mul_one] at hz
  have hz0 : (0 : ℝ) < z := (mul_pos_iff_of_pos_right (ht j)).mp (hz ▸ hv)
  have hz' : 0 < z := by exact_mod_cast hz0
  have hcast : (z.toNat : ℝ) = z := by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hz'.le]
  refine ⟨z.toNat, by omega, by rw [hcast, ← hz], ?_⟩
  intro i
  have he : (m i : ℝ) = ((z.toNat * n i : ℕ) : ℝ) := by
    apply mul_right_cancel₀ (ht i).ne'
    rw [Nat.cast_mul, mul_assoc, hn i, hm i, hz, hcast]
    ring
  exact_mod_cast he

end P6RAY

namespace P6RAY

open F16 Classical P6P34.Alternating
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "α" => F16.simpleRoot
local notation "G" => F16.CoxeterMatrix.geometricForm M

variable (χ : Bicolouring cs) {d : B → ℕ} {t : B → ℝ}
variable (hs : ∀ i, t i ^ 2 = (d i : ℝ))
include hs in
theorem column_true (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
    2 * t i * t j * G (α i) (α j))
    {j : B} (hj : χ.colour j = true) (i : B) :
    (P6SCALE.euler χ d i j : ℝ) =
      2 * t i * t j * G (α j) (α i) - (if i = j then t j ^ 2 else 0) := by
  have hr : (P6SCALE.euler χ d j i : ℝ) = if i = j then t j ^ 2 else 0 := by
    by_cases e : i = j
    · subst i
      simp [P6SCALE.euler, hs j]
    · simp [P6SCALE.euler, Ne.symm e, hj, e]
  rw [Glue.geometricForm_comm (α j), ← he i j, Int.cast_add, hr, add_sub_cancel_right]

include hs in
theorem column_false {j : B} (hj : χ.colour j = false) (i : B) :
    (P6SCALE.euler χ d i j : ℝ) = if i = j then t j ^ 2 else 0 := by
  by_cases e : i = j
  · subst i
    simp [P6SCALE.euler, hs j]
  by_cases h : M i j = 2
  · simp [P6SCALE.euler, e, h]
  have ne := Glue.colour_ne_of_adj χ (F36.Glue.coxeterGraph_adj_iff.mpr ⟨e, h⟩)
  have hi : χ.colour i = true := by
    cases hc : χ.colour i
    · exact (ne (hc.trans hj.symm)).elim
    · rfl
  simp [P6SCALE.euler, e, hi]

theorem form_sum (x : B →₀ ℝ) (j : B) :
    G (α j) x = ∑ i : B, x i * G (α j) (α i) := by
  have e : (∑ i : B, x i • α i) = x := by
    simpa only [simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one] using
      Finsupp.univ_sum_single x
  conv_lhs => rw [← e]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem black_apply (x : B →₀ ℝ) (j : B) :
    col χ true x j = x j - (if χ.colour j then 2 * G (α j) x else 0) := by
  rw [col, F44.Bridge.prod_apply]
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_filter]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [Glue.simpleRoot_apply_self]
  · intro i _ h
    simp [simpleRoot, h]
  · simp

include hs in
theorem column_sum (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
    2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n : B → ℕ} (hn : OnRay t x u n) (j : B) :
    (∑ i, (n i : ℝ) * (P6SCALE.euler χ d i j : ℝ)) =
      -(if χ.colour j then (1 : ℝ) else -1) * u * t j * col χ true x j := by
  have diag : (∑ i : B, (n i : ℝ) * (if i = j then t j ^ 2 else 0)) = u * x j * t j := by
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      rw [sq, ← mul_assoc, hn j]
    · intro i _ h
      simp [h]
    · simp
  rw [black_apply]
  cases h : χ.colour j with
  | false =>
    simp only [column_false χ hs h, diag]
    simp
    ring
  | true =>
    have hmain : (∑ i, (n i : ℝ) * (2 * t i * t j * G (α j) (α i))) =
        2 * u * t j * G (α j) x := by
      rw [form_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, show (n i : ℝ) * (2 * t i * t j) = 2 * (n i * t i) * t j by ring, hn i]
      ring
    simp only [column_true χ hs he h, mul_sub, Finset.sum_sub_distrib]
    rw [hmain, diag]
    simp
    ring

include hs in
theorem oriented (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
    2 * t i * t j * G (α i) (α j))
    {x y : B →₀ ℝ} {u v : ℝ} {n m : B → ℕ}
    (hn : OnRay t x u n) (hm : OnRay t y v m) :
    ((∑ i, ∑ j, (n i : ℤ) * (m j : ℤ) * P6SCALE.euler χ d i j : ℤ) : ℝ) =
      u * v * eul χ x y := by
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, eul, eps, F19.epsForm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (∑ i, (n i : ℝ) * (P6SCALE.euler χ d i j : ℝ)) * m j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = -(if χ.colour j then (1 : ℝ) else -1) * u * col χ true x j * ((m j : ℝ) * t j) := by
      rw [column_sum χ hs he hn]
      ring
    _ = _ := by rw [hm j]; ring

end P6RAY

section

namespace P6EUL
open F1 F16 P6HLAY P6P34.Alternating

set_option maxHeartbeats 1000000

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

theorem euler_pair (χ : Bicolouring cs) (x b : B →₀ ℝ) :
    eul χ x (dv χ b) = 2 * G x (P6V.lpt χ b) := by
  change eul χ x (col χ false b) = _
  rw [eul, ← eps_dual, col_col, eps_comm, F16.Glue.geometricForm_comm (M := M) x]
  have h := HXE1Aux.lamPair χ true b x
  rw [P6V.lpt, P6I3.unitProof_P6I3 B W M cs χ b]
  change eps χ b x = E1.formP M (E1.lamP χ true b) x
  rw [h]
  unfold eps F19.epsForm
  apply Finset.sum_congr rfl
  intro i _
  cases hc : χ.colour i <;> simp

private theorem initial (χ : Bicolouring cs) (i : B) :
    -(last χ i) ∈ lev χ 0 ∨ -(last χ i) ∈ lev χ 1 := by
  cases hc : χ.colour i
  · exact Or.inl ((RkVertex.mem_lev_zero χ _).mpr ⟨i, hc, by rw [last_white χ hc]⟩)
  · exact Or.inr ((RkVertex.mem_lev_one χ _).mpr ⟨i, hc, by rw [last_black χ hc, neg_neg]⟩)

private theorem level_module (hirr : IsIrreducible M) {s : ℕ} {a : B →₀ ℝ}
    (hs : s + 2 ≤ χ.order + 1) (ha : a ∈ lev χ s) : ModLab χ a := by
  have mem : a ∈ aPos cs := (F72.Rot.levelsL1_of cs hirr χ).1 s (by omega) ha
  refine ⟨mem, ?_⟩
  by_contra h
  obtain ⟨i, rfl⟩ := (last_iff χ).mp ⟨mem, h⟩
  have hn := F72.Prim.Rphi_mem_lev χ ha
  rw [last_rot] at hn
  have levEq := HXP6S3Aux.col_eq_at_level hirr hs hn
  rcases initial χ i with h0 | h1
  · have he := HXP6S3Aux.col_eq_at_level hirr (by omega) h0
    omega
  · have he := HXP6S3Aux.col_eq_at_level hirr (by omega) h1
    omega

private theorem previous (hirr : IsIrreducible M) {t : ℕ} {b : B →₀ ℝ}
    (ht : t ≤ χ.order + 1) (ht2 : 2 ≤ t) (hb : b ∈ lev χ t) :
    ∃ y, y ∈ lev χ (t-2) ∧ ModLab χ y ∧ Rphi χ y = b := by
  have hm : b ∈ lev χ (t - 2 + 2) := by rwa [Nat.sub_add_cancel ht2]
  have hh := (F72.Rot.levelsL1_of cs hirr χ).2.2 (t-2) (by omega)
  rw [Nat.mod_eq_of_lt (show t - 2 + 2 < χ.order + 2 by omega)] at hh
  rw [← hh] at hm
  obtain ⟨y, hy, rfl⟩ := hm
  exact ⟨y, hy, level_module hirr (by omega) hy, rfl⟩

private theorem first_eval {t : ℕ} {b : B →₀ ℝ} (ht : t < 2) (hb : b ∈ lev χ t) :
    ∃ i : B, dv χ b = firstRoot χ i := by
  interval_cases t
  · obtain ⟨i, hi, rfl⟩ := (RkVertex.mem_lev_zero χ _).mp hb
    exact ⟨i, by rw [firstRoot, last_white χ hi]⟩
  · obtain ⟨i, hi, rfl⟩ := (RkVertex.mem_lev_one χ _).mp hb
    exact ⟨i, by rw [firstRoot, last_black χ hi, neg_neg]⟩

private theorem rotate_both {x y : B →₀ ℝ} (hx : ModLab χ x) (hy : ModLab χ y) :
    eul χ (dv χ (Rphi χ x)) (dv χ (Rphi χ y)) = eul χ (dv χ x) (dv χ y) := by
  rw [rot_dv χ hy, eul_cox, rot_dv χ hx, eul_cox, neg_neg]

private theorem nonnegative (hirr : IsIrreducible M) {s t : ℕ} {a b : B →₀ ℝ}
    (hs : s ≤ χ.order + 1) (ha : a ∈ lev χ s) (hma : ModLab χ a)
    (hb : b ∈ lev χ t) (ht : t ≤ s) : 0 ≤ eul χ (dv χ a) (dv χ b) := by
  induction t using Nat.strong_induction_on generalizing s a b with
  | h t ih =>
    by_cases h : t < 2
    · obtain ⟨i, hi⟩ := first_eval h hb
      rw [hi, eul_first]
      exact hma.2 i
    obtain ⟨x, hx, mx, rfl⟩ := previous hirr hs (by omega) ha
    obtain ⟨y, hy, my, rfl⟩ := previous hirr (by omega) (by omega) hb
    rw [rotate_both mx my]
    exact ih (t-2) (by omega) (s := s-2) (by omega) hx mx hy (by omega)

private theorem zero_one {a b : B →₀ ℝ} (ha : a ∈ lev χ 0) (hb : b ∈ lev χ 1) :
    eul χ (dv χ a) (dv χ b) = 0 := by
  obtain ⟨i, hi, rfl⟩ := (RkVertex.mem_lev_zero χ _).mp ha
  obtain ⟨j, hj, rfl⟩ := (RkVertex.mem_lev_one χ _).mp hb
  have ne : i ≠ j := by intro he; subst j; simp [hi] at hj
  have x : dv χ (-simpleRoot i) = firstRoot χ i := by rw [firstRoot, last_white χ hi]
  have y : dv χ (simpleRoot j) = firstRoot χ j := by rw [firstRoot, last_black χ hj, neg_neg]
  rw [x, y, eul_first, first_white χ hi]
  simp [simpleRoot, Ne.symm ne]

private theorem adjacent (hirr : IsIrreducible M) {s : ℕ} {a b : B →₀ ℝ}
    (hs : s + 1 ≤ χ.order + 1) (ha : a ∈ lev χ s) (hb : b ∈ lev χ (s+1)) :
    eul χ (dv χ a) (dv χ b) = 0 := by
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases small : s < 2
    · interval_cases s
      · exact zero_one ha hb
      · obtain ⟨y, hy, my, rfl⟩ := previous hirr hs (by omega) hb
        rw [rot_dv χ my, eul_cox, zero_one hy ha, neg_zero]
    obtain ⟨x, hx, mx, rfl⟩ := previous hirr (by omega) (by omega) ha
    obtain ⟨y, hy, my, rfl⟩ := previous hirr hs (by omega) hb
    rw [show s + 1 - 2 = s - 2 + 1 by omega] at hy
    rw [rotate_both mx my]
    exact ih (s - 2) (by omega) (by omega) hx hy

private theorem vector_difference (hirr : IsIrreducible M) {s : ℕ} {a : B →₀ ℝ}
    (hs : s + 2 ≤ χ.order + 1) (ha : a ∈ lev χ s) :
    P6V.lpt χ a - P6V.lpt χ (Rphi χ a) = dv χ a := by
  rw [P6V.lpt, P6V.lpt, HXT42.rphi_eq_cox cs hirr χ hs ha, F44.Orth.xv_cox,
    ← map_sub, F44.Bridge.xv_sub] <;> rfl

theorem beta_min (hirr : IsIrreducible M) {a b : B →₀ ℝ} (ma : ModLab χ a) (hb : b ∈ aPos cs) :
    P6V.beta χ a b =
      G (P6V.lpt χ a) (P6V.lpt χ b) - min 0 (G (dv χ a) (P6V.lpt χ b)) := by
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨s, ⟨hs, ha⟩, _⟩ := hlevels.2.1 a ma.1
  obtain ⟨t, ⟨ht, hb⟩, _⟩ := hlevels.2.1 b hb
  rw [P6V.beta, HXP6S3Aux.col_eq_at_level hirr hs ha, HXP6S3Aux.col_eq_at_level hirr ht hb]
  have ep := euler_pair χ (dv χ a) b
  by_cases gap : s + 2 ≤ t
  · obtain ⟨y, hy, my, ey⟩ := previous hirr ht (by omega) hb
    have pos := nonnegative hirr (by omega) hy my ha (by omega)
    have neg : G (dv χ a) (P6V.lpt χ b) ≤ 0 := by
      rw [← ey, rot_dv χ my, eul_cox] at ep
      rw [ey] at ep
      linarith
    rw [if_pos gap, min_eq_right neg, ← vector_difference hirr (gap.trans ht) ha,
      map_sub, LinearMap.sub_apply]
    ring
  · have pos : 0 ≤ eul χ (dv χ a) (dv χ b) := by
      by_cases h : t ≤ s
      · exact nonnegative hirr hs ha ma hb h
      · have ht' : t = s + 1 := by omega
        subst t
        exact (adjacent hirr ht ha hb).ge
    rw [if_neg gap, min_eq_left (show 0 ≤ G (dv χ a) (P6V.lpt χ b) by linarith), sub_zero]

theorem beta_last (hirr : IsIrreducible M) {a b : B →₀ ℝ} (la : LastLab χ a) (hb : b ∈ aPos cs) :
    P6V.beta χ a b = G (P6V.lpt χ a) (P6V.lpt χ b) := by
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨s, ⟨hs, ha⟩, _⟩ := hlevels.2.1 a la.1
  obtain ⟨t, ⟨ht, hb⟩, _⟩ := hlevels.2.1 b hb
  rw [P6V.beta, HXP6S3Aux.col_eq_at_level hirr hs ha, HXP6S3Aux.col_eq_at_level hirr ht hb]
  exact if_neg (fun h => la.2 (level_module hirr (h.trans ht) ha).2)

end P6EUL
end

namespace P6SEPARATE
open P6HLAY P6P34.Dictionary
open scoped ModuleCat.Algebra
open Classical
set_option maxHeartbeats 1100000
variable (k : Type) [Field k] {H : Type} [Ring H] [Algebra k H] [Module.Finite k H]

section Decomp
include k
theorem finite_sub {X Y : ModuleCat.{0} H} (f : X →ₗ[H] Y)
    (hf : Function.Injective f) (hy : Module.Finite H Y) : Module.Finite H X := by
  letI : Module.Finite H Y := hy
  letI : Module.Finite k Y := Module.Finite.trans H Y
  letI : IsNoetherian H Y := isNoetherian_of_tower k inferInstance
  exact Module.Finite.of_injective f hf

theorem smaller_sub {X : ModuleCat.{0} H} (hx : Module.Finite H X)
    (S : Submodule H X) (hs : S ≠ ⊤) :
    Module.finrank k (ModuleCat.of H S) < Module.finrank k X := by
  let Y := ModuleCat.of H S
  let i : Y →ₗ[H] X := S.subtype
  letI : Module.Finite H X := hx
  letI : Module.Finite H Y := finite_sub k i S.subtype_injective hx
  letI : Module.Finite k X := Module.Finite.trans H X
  letI : Module.Finite k Y := Module.Finite.trans H Y
  have hi : Function.Injective (i.restrictScalars k) := S.subtype_injective
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi)
  intro eq
  have sur : Function.Surjective i :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  exact hs ((Submodule.range_subtype S).symm.trans (LinearMap.range_eq_top.mpr sur))

theorem finite_ind (P : ModuleCat.{0} H → Prop)
    (step : ∀ X : ModuleCat.{0} H, Module.Finite H X →
      (∀ S : Submodule H X, S ≠ ⊤ → P (ModuleCat.of H S)) → P X) :
    ∀ X : ModuleCat.{0} H, Module.Finite H X → P X := by
  suffices aux : ∀ n : ℕ, ∀ X : ModuleCat.{0} H, Module.Finite H X →
      Module.finrank k X = n → P X from fun X hx => aux _ X hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hx hn
    apply step X hx
    intro S hs
    exact ih _ ((smaller_sub k hx S hs).trans_eq hn) _
      (finite_sub k (X := ModuleCat.of H S) S.subtype S.subtype_injective hx) rfl

theorem module_induction (P : ModuleCat.{0} H → Prop)
    (zero : ∀ X : ModuleCat.{0} H, Subsingleton X → P X)
    (one : ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X → P X)
    (prod : ∀ X Y Z : ModuleCat.{0} H, Module.Finite H X → Module.Finite H Y →
      Module.Finite H Z → (X ≃ₗ[H] Y × Z) → P Y → P Z → P X) :
    ∀ X : ModuleCat.{0} H, Module.Finite H X → P X := by
  apply finite_ind k P
  intro X hx ih
  rcases subsingleton_or_nontrivial X with h0 | hn
  · exact zero X h0
  by_cases he : ∀ p q : Submodule H X, IsCompl p q → p = ⊥ ∨ q = ⊥
  · exact one X hx ⟨hn, he⟩
  obtain ⟨p, hp⟩ := not_forall.mp he
  obtain ⟨q, hq⟩ := not_forall.mp hp
  obtain ⟨hc, hz⟩ := not_imp.mp hq
  have ptop : p ≠ ⊤ := by
    intro eq
    apply hz
    exact Or.inr (by simpa [eq] using hc.disjoint.eq_bot)
  have qtop : q ≠ ⊤ := by
    intro eq
    apply hz
    exact Or.inl (by simpa [eq] using hc.disjoint.eq_bot)
  exact prod X (ModuleCat.of H p) (ModuleCat.of H q) hx
    (finite_sub k (X := ModuleCat.of H p) p.subtype p.subtype_injective hx)
    (finite_sub k (X := ModuleCat.of H q) q.subtype q.subtype_injective hx)
    (Submodule.prodEquivOfIsCompl p q hc).symm (ih p ptop) (ih q qtop)

theorem indec_factor (V : ModuleCat.{0} H) (fv : Module.Finite H V) (nv : Nontrivial V) :
    ∃ U : ModuleCat.{0} H, Module.Finite H U ∧ IndecMod U ∧
      ∃ (p : V →ₗ[H] U) (s : U →ₗ[H] V), Function.Surjective p ∧ Function.Injective s := by
  revert nv
  apply module_induction k (fun V => Nontrivial V →
    ∃ U : ModuleCat.{0} H, Module.Finite H U ∧ IndecMod U ∧
      ∃ (p : V →ₗ[H] U) (s : U →ₗ[H] V), Function.Surjective p ∧ Function.Injective s)
    _ _ _ V fv
  · intro X h ⟨⟨x,y,ne⟩⟩
    exact (ne (h.elim x y)).elim
  · intro X fx ix _
    exact ⟨X, fx, ix, LinearMap.id, LinearMap.id, Function.surjective_id, Function.injective_id⟩
  · intro X Y Z _ _ _ e iy iz nx
    rcases subsingleton_or_nontrivial Y with y0 | yn
    · have zn : Nontrivial Z := by
        obtain ⟨x,x',hne⟩ := nx.exists_pair_ne
        exact ⟨⟨(e x).2, (e x').2, fun h => hne (e.injective (Prod.ext (y0.elim _ _) h))⟩⟩
      obtain ⟨U, fu, iu, p, s, hp, hs⟩ := iz zn
      refine ⟨U, fu, iu, p.comp ((LinearMap.snd H Y Z).comp e.toLinearMap),
        e.symm.toLinearMap.comp ((LinearMap.inr H Y Z).comp s), ?_, ?_⟩
      · intro u
        obtain ⟨z,hz⟩ := hp u
        refine ⟨e.symm (0,z), ?_⟩
        change p (e (e.symm (0,z))).2 = u
        rw [e.apply_symm_apply]
        exact hz
      · intro u w h
        exact hs (congrArg Prod.snd (e.symm.injective h))
    · obtain ⟨U, fu, iu, p, s, hp, hs⟩ := iy yn
      refine ⟨U, fu, iu, p.comp ((LinearMap.fst H Y Z).comp e.toLinearMap),
        e.symm.toLinearMap.comp ((LinearMap.inl H Y Z).comp s), ?_, ?_⟩
      · intro u
        obtain ⟨y,hy⟩ := hp u
        refine ⟨e.symm (y,0), ?_⟩
        change p (e (e.symm (y,0))).1 = u
        rw [e.apply_symm_apply]
        exact hy
      · intro u w h
        exact hs (congrArg Prod.fst (e.symm.injective h))
end Decomp

variable {X Y U P K : ModuleCat.{0} H}

theorem ext_of_extend {i : K →ₗ[H] P} {p : P →ₗ[H] X} (pr : Module.Projective H P)
    (hp : Function.Surjective p) (he : Function.Exact i p)
    (e : ∀ a : K →ₗ[H] Y, ∃ b : P →ₗ[H] Y, ∀ z, b (i z) = a z) : ExtZero X Y := by
  intro E f g hf hg hex
  letI : Module.Projective H P := pr
  obtain ⟨l,hl⟩ := Module.projective_lifting_property g p hg
  have mem : ∀ z, l (i z) ∈ LinearMap.range f := by
    intro z
    apply (hex _).mp
    exact (DFunLike.congr_fun hl (i z)).trans (he.apply_apply_eq_zero z)
  let t : K →ₗ[H] LinearMap.range f := (l.comp i).codRestrict _ mem
  let a := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp t
  have ha : ∀ z, f (a z) = l (i z) := fun z =>
    congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply (t z))
  obtain ⟨b,hb⟩ := e a
  have van : ∀ z, (l - f.comp b) (i z) = 0 := by
    intro z
    change l (i z) - f (b (i z)) = 0
    rw [hb, ha, sub_self]
  obtain ⟨u, hu⟩ := descends hp he (l - f.comp b) van
  refine ⟨u, LinearMap.ext ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := hp x
  change g (u (p z)) = p z
  rw [hu, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hex.apply_apply_eq_zero, sub_zero]
  exact DFunLike.congr_fun hl z

theorem quotient_ext (her : IsHeredRing H) (e : ExtZero X Y)
    {q : Y →ₗ[H] U} (hq : Function.Surjective q) : ExtZero X U := by
  intro E i p _ hp he
  have hc : Function.Exact (i.comp q) p := by
    intro a
    rw [he a]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨y, rfl⟩ := hq u
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨q y, rfl⟩
  obtain ⟨l,hl⟩ := hered_lifts her hp hc e (LinearMap.id : X →ₗ[H] X)
  exact ⟨l, LinearMap.ext hl⟩

theorem sub_ext (her : IsHeredRing H) (e : ExtZero X Y)
    {j : U →ₗ[H] X} (hj : Function.Injective j) : ExtZero U Y := by
  let A := ModuleCat.of H (X →₀ H)
  let p : A →ₗ[H] X := Finsupp.linearCombination H id
  have hp : Function.Surjective p := fun x => ⟨Finsupp.single x 1, by
    erw [Finsupp.linearCombination_single]
    simp⟩
  let L := LinearMap.ker p
  let K := ModuleCat.of H L
  let i : K →ₗ[H] A := L.subtype
  have hi : Function.Injective i := L.subtype_injective
  have hx : Function.Exact i p := LinearMap.exact_subtype_ker_map p
  letI : Module.Projective H A := by
    change Module.Projective H (X →₀ H)
    infer_instance
  let D := (LinearMap.range j).comap p
  let Q := ModuleCat.of H D
  let l : Q →ₗ[H] A := D.subtype
  let k' : K →ₗ[H] Q := i.codRestrict D (fun z => show p (i z) ∈ LinearMap.range j from by
    rw [hx.apply_apply_eq_zero]
    exact Submodule.zero_mem _)
  let t : Q →ₗ[H] LinearMap.range j := (p.comp l).codRestrict _ (fun x => x.2)
  let q : Q →ₗ[H] U := (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp t
  have rel : ∀ z, j (q z) = p (l z) := fun z =>
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply (t z))
  have hq : Function.Surjective q := by
    intro u
    obtain ⟨a,ha⟩ := hp (j u)
    let z : Q := ⟨a, show p a ∈ LinearMap.range j from ⟨u,ha.symm⟩⟩
    exact ⟨z,hj ((rel z).trans ha)⟩
  have he : Function.Exact k' q := by
    intro z
    constructor
    · intro hz
      have : p (l z) = 0 := by rw [← rel, hz, map_zero]
      obtain ⟨a,ha⟩ := (hx _).mp this
      exact ⟨a, D.subtype_injective ha⟩
    · rintro ⟨a, rfl⟩
      exact hj ((rel _).trans ((hx.apply_apply_eq_zero a).trans (map_zero j).symm))
  apply ext_of_extend (her A D) hq he
  intro a
  obtain ⟨b,hb⟩ := extends_of_ext e hi hp hx a
  exact ⟨b.comp l, hb⟩

def Rigid (H : Type) [Ring H] : Prop :=
  ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X → ExtZero X X

def Ordered (d : ModuleCat.{0} H → ℕ) : Prop :=
  ∀ X Y : ModuleCat.{0} H, Module.Finite H X → IndecMod X → Module.Finite H Y →
    IndecMod Y → ExtZero X Y → ¬HomZero X Y →
      d Y ≤ d X ∧ (d Y = d X → Nonempty (X ≃ₗ[H] Y))

include k
theorem hom_order (her : IsHeredRing H) (rig : Rigid H) {d : ModuleCat.{0} H → ℕ}
    (ord : Ordered d) (fx : Module.Finite H X) (ix : IndecMod X)
    (fy : Module.Finite H Y) (iy : IndecMod Y) (f : X →ₗ[H] Y) (nf : f ≠ 0) :
    d Y ≤ d X ∧ (d Y = d X → Nonempty (X ≃ₗ[H] Y)) := by
  let V := ModuleCat.of H (LinearMap.range f)
  let a : X →ₗ[H] V := f.rangeRestrict
  let b : V →ₗ[H] Y := (LinearMap.range f).subtype
  have ha : Function.Surjective a := f.surjective_rangeRestrict
  have hb : Function.Injective b := (LinearMap.range f).subtype_injective
  letI : Module.Finite H X := fx
  have fv : Module.Finite H V := Module.Finite.of_surjective a ha
  have nv : Nontrivial V := by
    rcases subsingleton_or_nontrivial V with h | h
    · exact (nf (LinearMap.ext fun x => (congrArg b (h.elim (a x) 0)).trans (map_zero b))).elim
    · exact h
  obtain ⟨U,fu,iu,p,s,hp,hs⟩ := indec_factor k V fv nv
  have epi : Function.Surjective (p.comp a) := hp.comp ha
  have mono : Function.Injective (b.comp s) := hb.comp hs
  have hn : ¬ HomZero X U := by
    intro h
    obtain ⟨u,v,ne⟩ := iu.1.exists_pair_ne
    obtain ⟨x,rfl⟩ := epi u
    obtain ⟨y,rfl⟩ := epi v
    apply ne
    rw [h (p.comp a)]
    rfl
  have hn' : ¬ HomZero U Y := by
    intro h
    obtain ⟨u,v,ne⟩ := iu.1.exists_pair_ne
    apply ne
    apply mono
    rw [h (b.comp s)]
    rfl
  obtain ⟨h₁,h₁'⟩ := ord X U fx ix fu iu (quotient_ext her (rig X fx ix) epi) hn
  obtain ⟨h₂,h₂'⟩ := ord U Y fu iu fy iy (sub_ext her (rig Y fy iy) mono) hn'
  refine ⟨h₂.trans h₁, fun h => ?_⟩
  obtain ⟨e⟩ := h₁' (by omega)
  obtain ⟨e'⟩ := h₂' (by omega)
  exact ⟨e.trans e'⟩

theorem separation (her : IsHeredRing H) (rig : Rigid H) {d : ModuleCat.{0} H → ℕ}
    (ord : Ordered d) (fx : Module.Finite H X) (ix : IndecMod X)
    (fy : Module.Finite H Y) (iy : IndecMod Y) (h : ¬HomZero X Y) : ExtZero X Y := by
  unfold HomZero at h
  obtain ⟨f,nf⟩ := not_forall.mp h
  obtain ⟨xy,eq⟩ := hom_order k her rig ord fx ix fy iy f nf
  by_contra bad
  apply bad
  intro E i g _ hg he
  letI : Module.Finite H X := fx
  letI : Module.Finite H Y := fy
  have fe : Module.Finite H E := Module.Finite.of_exact he hg
  let P := fun U : ModuleCat.{0} H => ∀ (p : E →ₗ[H] U) (s : U →ₗ[H] E),
    ∃ t : X →ₗ[H] E, ∀ z, g (t (g z)) = g (s (p z))
  have sum : ∀ U : ModuleCat.{0} H, Module.Finite H U → P U := by
    apply module_induction k P
    · intro U h0 p s
      exact ⟨0, fun z => by rw [h0.elim (p z) 0, map_zero]; rfl⟩
    · intro U fu iu p s
      by_cases hs : g.comp s = 0
      · refine ⟨0, fun z => ?_⟩
        change g 0 = (g.comp s) (p z)
        rw [hs, map_zero]
        rfl
      by_cases hp : p.comp i = 0
      · obtain ⟨v,hv⟩ := descends hg he p (fun z => DFunLike.congr_fun hp z)
        refine ⟨s.comp v, fun z => ?_⟩
        rw [LinearMap.comp_apply, hv]
      have yu := (hom_order k her rig ord fy iy fu iu (p.comp i) hp).1
      have ux := (hom_order k her rig ord fu iu fx ix (g.comp s) hs).1
      obtain ⟨e⟩ := eq (by omega)
      exact (bad (ext_retract (rig X fx ix) e.symm.toLinearMap e.toLinearMap
        e.apply_symm_apply)).elim
    · intro U V W _ _ _ e hv hw p s
      let v := (LinearMap.fst H V W).comp (e.toLinearMap.comp p)
      let w := (LinearMap.snd H V W).comp (e.toLinearMap.comp p)
      let a := s.comp (e.symm.toLinearMap.comp (LinearMap.inl H V W))
      let b := s.comp (e.symm.toLinearMap.comp (LinearMap.inr H V W))
      obtain ⟨t,ht⟩ := hv v a
      obtain ⟨t',ht'⟩ := hw w b
      refine ⟨t+t', fun z => ?_⟩
      rw [LinearMap.add_apply, map_add, ht, ht', ← map_add]
      apply congrArg g
      change s (e.symm ((e (p z)).1, 0)) + s (e.symm (0, (e (p z)).2)) = s (p z)
      rw [← map_add, ← map_add, show ((e (p z)).1, (0 : W)) + ((0 : V), (e (p z)).2) =
        e (p z) from Prod.ext (add_zero _) (zero_add _), e.symm_apply_apply]
  obtain ⟨t,ht⟩ := sum E fe LinearMap.id LinearMap.id
  refine ⟨t, LinearMap.ext ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := hg x
  exact ht z

end P6SEPARATE

namespace P6EUL
open F1 F16 P6HLAY P6P34.Alternating
set_option maxHeartbeats 1100000
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem same_level (hirr : IsIrreducible M) {s : ℕ} {a b : B →₀ ℝ}
    (hs : s ≤ χ.order + 1) (ha : a ∈ lev χ s) (hb : b ∈ lev χ s)
    (pos : 0 < eul χ (dv χ a) (dv χ b)) : a = b := by
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases small : s < 2
    · interval_cases s
      · obtain ⟨i,hi,rfl⟩ := (RkVertex.mem_lev_zero χ _).mp ha
        obtain ⟨j,hj,rfl⟩ := (RkVertex.mem_lev_zero χ _).mp hb
        by_cases eq : i = j
        · rw [eq]
        have y : dv χ (-simpleRoot j) = firstRoot χ j := by rw [firstRoot, last_white χ hj]
        have x : dv χ (-simpleRoot i) = firstRoot χ i := by rw [firstRoot, last_white χ hi]
        rw [y, eul_first, x, first_white χ hi] at pos
        simp [simpleRoot, Ne.symm eq] at pos
      · obtain ⟨i,hi,rfl⟩ := (RkVertex.mem_lev_one χ _).mp ha
        obtain ⟨j,hj,rfl⟩ := (RkVertex.mem_lev_one χ _).mp hb
        by_cases eq : i = j
        · rw [eq]
        have y : dv χ (simpleRoot j) = firstRoot χ j := by rw [firstRoot, last_black χ hj, neg_neg]
        have x : col χ false (simpleRoot i) j = simpleRoot i j :=
          F20.TauApi.TauInt.prod_apply_of_colour_ne cs (F20.Glue.ofF16 χ) false (simpleRoot i)
            (show χ.colour j ≠ false by simp [hj])
        rw [y, eul_first] at pos
        change 0 < col χ false (simpleRoot i) j at pos
        rw [x] at pos
        simp [simpleRoot, Ne.symm eq] at pos
    obtain ⟨x,hx,mx,rfl⟩ := previous hirr hs (by omega) ha
    obtain ⟨y,hy,my,rfl⟩ := previous hirr hs (by omega) hb
    rw [rotate_both mx my] at pos
    exact congrArg (Rphi χ) (ih (s-2) (by omega) (by omega) hx hy pos)

theorem positive_order (hirr : IsIrreducible M) {x y : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs) (pos : 0 < eul χ x y) :
    P6V.col χ (cut χ y) ≤ P6V.col χ (cut χ x) ∧
      (P6V.col χ (cut χ y) = P6V.col χ (cut χ x) → x = y) := by
  obtain ⟨mx,ex⟩ := mod_of_pos χ hx
  obtain ⟨my,ey⟩ := mod_of_pos χ hy
  have pos' : 0 < eul χ (dv χ (cut χ x)) (dv χ (cut χ y)) := by rwa [ex, ey]
  have levels := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨s, ⟨hs,ha⟩, _⟩ := levels.2.1 _ mx.1
  obtain ⟨t, ⟨ht,hb⟩, _⟩ := levels.2.1 _ my.1
  rw [HXP6S3Aux.col_eq_at_level hirr hs ha, HXP6S3Aux.col_eq_at_level hirr ht hb]
  constructor
  · by_contra gap
    by_cases adj : t = s + 1
    · subst t
      rw [adjacent hirr ht ha hb] at pos'
      exact lt_irrefl _ pos'
    obtain ⟨z,hz,mz,ez⟩ := previous hirr ht (by omega) hb
    have nn := nonnegative hirr (by omega) hz mz ha (by omega)
    rw [← ez, rot_dv χ mz, eul_cox] at pos'
    exact (not_lt_of_ge nn) (neg_pos.mp pos')
  · intro eq
    subst t
    exact cut_inj χ (posmem hx) (posmem hy) (same_level hirr hs ha hb pos')
end P6EUL

namespace P6SIGNTEST
open P6HLAY P6P34.Dictionary P6SEPARATE
open scoped ModuleCat.Algebra
set_option maxHeartbeats 1100000
variable (k : Type) [Field k] {H : Type} [Ring H] [Algebra k H] [Module.Finite k H]

theorem finite_hom (X Y : ModuleCat.{0} H) (fx : Module.Finite H X) (fy : Module.Finite H Y) :
    Module.Finite k (X →ₗ[H] Y) := by
  letI : Module.Finite H X := fx
  letI : Module.Finite H Y := fy
  letI : Module.Finite k X := Module.Finite.trans H X
  letI : Module.Finite k Y := Module.Finite.trans H Y
  let l : (X →ₗ[H] Y) →ₗ[k] (X →ₗ[k] Y) :=
    { toFun := fun f => f.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective l (fun _ _ h => LinearMap.ext (fun x => DFunLike.congr_fun h x))

def Bounds (A B : Prop) (e : ℝ) : Prop :=
  (A → 0 ≤ e) ∧ (B → e ≤ 0) ∧ (A → ¬B → 0 < e) ∧ (B → ¬A → e < 0)

theorem linear_bounds {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] [Module.Finite k W]
    (f : V →ₗ[k] W) {u e : ℝ} (hu : 0 < u)
    (eqe : (((Module.finrank k V : ℤ) - (Module.finrank k W : ℤ) : ℤ) : ℝ) = u * e) :
    Bounds (Function.Surjective f) (Function.Injective f) e := by
  push_cast at eqe
  have inj := fun h : Function.Injective f => LinearMap.finrank_le_finrank_of_injective h
  have sur := fun h : Function.Surjective f => LinearMap.finrank_le_finrank_of_surjective h
  refine ⟨fun s => ?_, fun i => ?_, fun s ni => ?_, fun i ns => ?_⟩
  · have le : (Module.finrank k W : ℝ) ≤ Module.finrank k V := by exact_mod_cast sur s
    nlinarith
  · have le : (Module.finrank k V : ℝ) ≤ Module.finrank k W := by exact_mod_cast inj i
    nlinarith
  · have ne : Module.finrank k V ≠ Module.finrank k W := fun h =>
      ni ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr s)
    have lt : (Module.finrank k W : ℝ) < Module.finrank k V := by
      exact_mod_cast lt_of_le_of_ne (sur s) (Ne.symm ne)
    nlinarith
  · have ne : Module.finrank k V ≠ Module.finrank k W := fun h =>
      ns ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp i)
    have lt : (Module.finrank k V : ℝ) < Module.finrank k W := by
      exact_mod_cast lt_of_le_of_ne (inj i) ne
    nlinarith

theorem test (her : IsHeredRing H) {X Y : ModuleCat.{0} H} (fx : Module.Finite H X)
    (fy : Module.Finite H Y) {e : ℝ}
    (idx : ∀ P K : ModuleCat.{0} H, Module.Finite H P → Module.Finite H K →
      Module.Projective H P → Module.Projective H K →
      ∀ (i : K →ₗ[H] P) (p : P →ₗ[H] X), Function.Injective i → Function.Surjective p →
        Function.Exact i p → ∃ u : ℝ, 0 < u ∧
          (((Module.finrank k (P ⟶ Y) : ℤ) - (Module.finrank k (K ⟶ Y) : ℤ) : ℤ) : ℝ) = u * e) :
    Bounds (ExtZero X Y) (HomZero X Y) e := by
  letI : Module.Finite H X := fx
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' H X
  let P := ModuleCat.of H (Fin n → H)
  let p : P →ₗ[H] X := g
  let K := ModuleCat.of H (LinearMap.ker p)
  let i : K →ₗ[H] P := (LinearMap.ker p).subtype
  have hi : Function.Injective i := (LinearMap.ker p).subtype_injective
  have hp : Function.Surjective p := hg
  have hex : Function.Exact i p := LinearMap.exact_subtype_ker_map p
  have fp : Module.Finite H P := by change Module.Finite H (Fin n → H); infer_instance
  letI : Module.Projective H P := by change Module.Projective H (Fin n → H); infer_instance
  have fk : Module.Finite H K := P6SEPARATE.finite_sub k i hi fp
  have pk : Module.Projective H K := her P (LinearMap.ker p)
  obtain ⟨u,hu,he⟩ := idx P K fp fk inferInstance pk i p hi hp hex
  let a : (P ⟶ Y) ≃ₗ[k] (P →ₗ[H] Y) := ModuleCat.homLinearEquiv
  let b : (K ⟶ Y) ≃ₗ[k] (K →ₗ[H] Y) := ModuleCat.homLinearEquiv
  rw [a.finrank_eq,b.finrank_eq] at he
  letI : Module.Finite k (P →ₗ[H] Y) := finite_hom k P Y fp fy
  letI : Module.Finite k (K →ₗ[H] Y) := finite_hom k K Y fk fy
  let f : (P →ₗ[H] Y) →ₗ[k] (K →ₗ[H] Y) :=
    { toFun := fun v => v.comp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sur : ExtZero X Y ↔ Function.Surjective f := by
    constructor
    · intro ext w
      obtain ⟨v,hv⟩ := extends_of_ext ext hi hp hex w
      exact ⟨v, LinearMap.ext hv⟩
    · intro s
      apply ext_of_extend (P := P) inferInstance hp hex
      intro w
      obtain ⟨v,hv⟩ := s w
      exact ⟨v, DFunLike.congr_fun hv⟩
  have inj : HomZero X Y ↔ Function.Injective f := by
    constructor
    · intro h v w heq
      have van : ∀ z, (v-w) (i z) = 0 := fun z => sub_eq_zero.mpr (DFunLike.congr_fun heq z)
      obtain ⟨t,ht⟩ := descends hp hex (v-w) van
      apply sub_eq_zero.mp
      exact LinearMap.ext (fun z => (ht z).symm.trans (DFunLike.congr_fun (h t) (p z)))
    · intro hf v
      have hz : f (v.comp p) = f 0 := by
        refine LinearMap.ext fun z => ?_
        change v (p (i z)) = 0
        rw [hex.apply_apply_eq_zero, map_zero]
      refine LinearMap.ext fun x => ?_
      obtain ⟨z,rfl⟩ := hp x
      exact DFunLike.congr_fun (hf hz) z
  rw [sur,inj]
  exact linear_bounds k f hu he
end P6SIGNTEST

namespace P6SIGNS
open F1 F16 P6HLAY P6P34.Alternating P6P34.Dictionary P6SEPARATE P6SIGNTEST
open scoped ModuleCat.Algebra
open Classical
set_option maxHeartbeats 1800000
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
  {H : Type} [Ring H]

theorem ordered_test (hirr : IsIrreducible M) (her : IsHeredRing H)
    (root : (B →₀ ℝ) → ModuleCat.{0} H)
    (all_root : ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X →
      ∃ x ∈ positiveRoots cs, Nonempty (X ≅ root x))
    (bounds : ∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs,
      Bounds (ExtZero (root x) (root y)) (HomZero (root x) (root y)) (eul χ x y)) :
    ∃ grade : ModuleCat.{0} H → ℕ, Ordered grade := by
  let good := fun X : ModuleCat.{0} H => Module.Finite H X ∧ IndecMod X
  have covers : ∀ X : {X : ModuleCat.{0} H // good X},
      ∃ x ∈ positiveRoots cs, Nonempty (X.val ≅ root x) :=
    fun X => all_root X.val X.property.1 X.property.2
  choose a ha ea using covers
  let grade := fun X : ModuleCat.{0} H =>
    if h : good X then P6V.col χ (cut χ (a ⟨X,h⟩)) else 0
  refine ⟨grade, ?_⟩
  intro X Y fx ix fy iy ext hom
  have gx : good X := ⟨fx,ix⟩
  have gy : good Y := ⟨fy,iy⟩
  let x := a ⟨X,gx⟩
  let y := a ⟨Y,gy⟩
  have hx : x ∈ positiveRoots cs := ha ⟨X,gx⟩
  have hy : y ∈ positiveRoots cs := ha ⟨Y,gy⟩
  obtain ⟨ex⟩ := ea ⟨X,gx⟩
  obtain ⟨ey⟩ := ea ⟨Y,gy⟩
  let u : X ≃ₗ[H] root x := ex.toLinearEquiv
  let v : Y ≃ₗ[H] root y := ey.toLinearEquiv
  have e : ExtZero (root x) (root y) := by
    have e' : ExtZero (root x) Y := sub_ext her ext
      (j := u.symm.toLinearMap) u.symm.injective
    exact ext_retract e' v.symm.toLinearMap v.toLinearMap v.apply_symm_apply
  have n : ¬HomZero (root x) (root y) := by
    intro z
    apply hom
    intro f
    apply LinearMap.ext
    intro t
    have h : v (f (u.symm (u t))) = 0 :=
      DFunLike.congr_fun (z (v.toLinearMap.comp (f.comp u.symm.toLinearMap))) (u t)
    rw [u.symm_apply_apply] at h
    exact v.injective (h.trans (map_zero v).symm)
  have pos := (bounds x hx y hy).2.2.1 e n
  obtain ⟨le,eq⟩ := P6EUL.positive_order hirr hx hy pos
  have xg : grade X = P6V.col χ (cut χ x) := dif_pos gx
  have yg : grade Y = P6V.col χ (cut χ y) := dif_pos gy
  rw [xg,yg]
  refine ⟨le,fun h => ?_⟩
  have xy := eq h
  have iso : Nonempty (X ≃ₗ[H] root y) := xy ▸ (show Nonempty (X ≃ₗ[H] root x) from ⟨u⟩)
  obtain ⟨u'⟩ := iso
  exact ⟨u'.trans v.symm⟩

theorem signs (hirr : IsIrreducible M)
    (k : Type) [Field k] [Algebra k H] [Module.Finite k H]
    (her : IsHeredRing H) (rig : Rigid H)
    (root : (B →₀ ℝ) → ModuleCat.{0} H)
    (finite_root : ∀ x ∈ positiveRoots cs, Module.Finite H (root x))
    (indec_root : ∀ x ∈ positiveRoots cs, IndecMod (root x))
    (all_root : ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X →
      ∃ x ∈ positiveRoots cs, Nonempty (X ≅ root x))
    (dimv : ModuleCat.{0} H → B → ℕ)
    (t : B → ℝ) (d : B → ℕ) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (ray : ∀ x ∈ positiveRoots cs, ∃ u : ℝ, 0 < u ∧
      ∀ i, (dimv (root x) i : ℝ) * t i = u * x i)
    (euler : ∀ (N X P0 P1 : ModuleCat.{0} H), Module.Finite H N → Module.Finite H X →
      Module.Finite H P0 → Module.Finite H P1 → Module.Projective H P0 → Module.Projective H P1 →
      ∀ (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N), Function.Injective f → Function.Surjective g →
        Function.Exact f g →
        (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
          = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * P6SCALE.euler χ d i j)
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    ∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs,
      (ExtZero (root x) (root y) ↔ 0 ≤ eul χ x y) ∧
        (HomZero (root x) (root y) ↔ eul χ x y ≤ 0) := by
  have bounds : ∀ x ∈ positiveRoots cs, ∀ y ∈ positiveRoots cs,
      Bounds (ExtZero (root x) (root y)) (HomZero (root x) (root y)) (eul χ x y) := by
    intro x hx y hy
    obtain ⟨u,hu,hx'⟩ := ray x hx
    obtain ⟨v,hv,hy'⟩ := ray y hy
    apply P6SIGNTEST.test k her (finite_root x hx) (finite_root y hy)
    intro P K fp fk pp pk i p hi hp hex
    refine ⟨u*v, mul_pos hu hv, ?_⟩
    rw [euler _ _ P K (finite_root x hx) (finite_root y hy) fp fk pp pk i p hi hp hex]
    exact P6RAY.oriented χ hs he hx' hy'
  obtain ⟨grade,ord⟩ := ordered_test χ hirr her root all_root bounds
  intro x hx y hy
  obtain ⟨lo,up,lt,gt⟩ := bounds x hx y hy
  have sep := P6SEPARATE.separation k her rig ord (finite_root x hx)
    (indec_root x hx) (finite_root y hy) (indec_root y hy)
  refine ⟨⟨lo,fun h => ?_⟩,⟨up,fun h => ?_⟩⟩
  · by_contra ne
    have zero : HomZero (root x) (root y) := by
      by_contra n
      exact ne (sep n)
    exact (not_lt_of_ge h) (gt zero ne)
  · by_contra n
    exact (not_lt_of_ge h) (lt (sep n) n)
end P6SIGNS

namespace P6SIGNS
open F1 F16 P6HLAY P6P34.Alternating P6P34.Dictionary P6SEPARATE
open scoped ModuleCat.Algebra
set_option maxHeartbeats 1800000
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
  {H : Type} [Ring H]
noncomputable def build (hirr : IsIrreducible M)
    (k : Type) [Field k] [Algebra k H] [Module.Finite k H]
    (her : IsHeredRing H)
    (root : (B →₀ ℝ) → ModuleCat.{0} H)
    (finite_root : ∀ x ∈ positiveRoots cs, Module.Finite H (root x))
    (indec_root : ∀ x ∈ positiveRoots cs, IndecMod (root x))
    (all_root : ∀ X : ModuleCat.{0} H, Module.Finite H X → IndecMod X →
      ∃ x ∈ positiveRoots cs, Nonempty (X ≅ root x))
    (dimv : ModuleCat.{0} H → B → ℕ)
    (t : B → ℝ) (d : B → ℕ) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (ray : ∀ x ∈ positiveRoots cs, ∃ u : ℝ, 0 < u ∧
      ∀ i, (dimv (root x) i : ℝ) * t i = u * x i)
    (euler : ∀ (N X P0 P1 : ModuleCat.{0} H), Module.Finite H N → Module.Finite H X →
      Module.Finite H P0 → Module.Finite H P1 → Module.Projective H P0 → Module.Projective H P1 →
      ∀ (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N), Function.Injective f → Function.Surjective g →
        Function.Exact f g →
        (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
          = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * P6SCALE.euler χ d i j)
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (rigRoot : ∀ x ∈ positiveRoots cs, ExtZero (root x) (root x))
    (simple : ∀ i, IsSimpleModule H (root (simpleRoot i)))
    (all_simple : ∀ X : ModuleCat.{0} H, IsSimpleModule H X →
      ∃ i, Nonempty (X ≅ root (simpleRoot i)))
    (dimv_simple : ∀ i, dimv (root (simpleRoot i)) = Pi.single i 1)
    (add : ∀ (X Y Z : ModuleCat.{0} H), Module.Finite H Y → ∀ (f : X →ₗ[H] Y) (g : Y →ₗ[H] Z),
      Function.Injective f → Function.Surjective g → Function.Exact f g → dimv Y = dimv X + dimv Z)
    (t_pos : ∀ i, 0 < t i)
    (enddim : ∀ i, d i = Module.finrank k (root (simpleRoot i) ⟶ root (simpleRoot i))) :
    RootData χ := by
  have rig : Rigid H := by
    intro X fx ix
    obtain ⟨x,hx,⟨f⟩⟩ := all_root X fx ix
    let u : X ≃ₗ[H] root x := f.toLinearEquiv
    have a : ExtZero X (root x) := sub_ext her (rigRoot x hx)
      (j := u.toLinearMap) u.injective
    exact ext_retract a u.toLinearMap u.symm.toLinearMap u.symm_apply_apply
  exact {
    k := k
    H := H
    hered := her
    root := root
    finite_root := finite_root
    indec_root := indec_root
    all_root := all_root
    simple := simple
    all_simple := all_simple
    dimv := dimv
    dimv_simple := dimv_simple
    add := add
    t := t
    t_pos := t_pos
    t_sq := fun i => by rw [hs, enddim]
    ray := ray
    ev := P6SCALE.euler χ d
    euler := euler
    ev_sym := he
    signs := P6SIGNS.signs χ hirr k her rig root finite_root indec_root all_root
      dimv t d hs ray euler he }
end P6SIGNS

noncomputable section
namespace P6Species

open MulOpposite
abbrev k := ZMod 2
abbrev K (n : ℕ) := GaloisField 2 n

structure Spec (B E : Type) where
  d : B → ℕ
  m : E → ℕ
  src : E → B
  tgt : E → B
  atSrc : ∀ e, K (d (src e)) →ₐ[k] K (m e)
  atTgt : ∀ e, K (d (tgt e)) →ₐ[k] K (m e)

namespace Spec
variable {B E : Type} (S : Spec B E)

abbrev D := ∀ i : B, K (S.d i)
abbrev A := ∀ e : E, K (S.m e)

def leftMap : S.D →ₐ[k] S.A :=
  AlgHom.pi fun e => (S.atTgt e).comp (Pi.evalAlgHom k (fun i => K (S.d i)) (S.tgt e))

def rightMap : S.D →ₐ[k] S.A :=
  AlgHom.pi fun e => (S.atSrc e).comp (Pi.evalAlgHom k (fun i => K (S.d i)) (S.src e))

def fromOp : S.Dᵐᵒᵖ →+* S.A where
  toFun x := S.rightMap x.unop
  map_one' := S.rightMap.map_one
  map_zero' := S.rightMap.map_zero
  map_add' x y := S.rightMap.map_add x.unop y.unop
  map_mul' x y := by
    change S.rightMap (y.unop * x.unop) = S.rightMap x.unop * S.rightMap y.unop
    rw [mul_comm, map_mul]

instance leftAction : Module S.D S.A := Module.compHom S.A S.leftMap.toRingHom
instance rightAction : Module S.Dᵐᵒᵖ S.A := Module.compHom S.A S.fromOp

instance actionsComm : SMulCommClass S.D S.Dᵐᵒᵖ S.A where
  smul_comm x y a := mul_left_comm (S.leftMap x) (S.fromOp y) a

instance leftTower : IsScalarTower k S.D S.A where
  smul_assoc c x a := by
    change S.leftMap (c • x) * a = c • (S.leftMap x * a)
    rw [map_smul, smul_mul_assoc]

instance rightTower : IsScalarTower k S.Dᵐᵒᵖ S.A where
  smul_assoc c x a := by
    change S.rightMap (c • x.unop) * a = c • (S.rightMap x.unop * a)
    rw [map_smul, smul_mul_assoc]

abbrev H := TrivSqZeroExt S.D S.A

example : Ring S.H := inferInstance
example : Algebra k S.H := inferInstance

instance finiteH [Finite B] [Finite E] : Module.Finite k S.H := by
  haveI : Finite S.H := by
    change Finite (S.D × S.A)
    infer_instance
  infer_instance

theorem product (x y : S.H) (i : B) (e : E) :
    (x * y).fst i = x.fst i * y.fst i ∧
    (x * y).snd e = S.atTgt e (x.fst (S.tgt e)) * y.snd e +
      S.atSrc e (y.fst (S.src e)) * x.snd e :=
  ⟨rfl, rfl⟩

theorem squareZero (a b : S.A) :
    (TrivSqZeroExt.inr a * TrivSqZeroExt.inr b : S.H) = 0 :=
  TrivSqZeroExt.inr_mul_inr S.D a b

end Spec

private def embed {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) : K d →ₐ[k] K n :=
  Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [GaloisField.finrank 2 hd.ne', GaloisField.finrank 2 hn.ne']
    exact h))

variable {B W : Type} [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

abbrev Arrow := {p : B × B // (F36.coxeterGraph M).Adj p.1 p.2 ∧ χ.colour p.1 = false}

def mkSpecies (d : B → ℕ) (hd : ∀ i, 0 < d i)
    (hv : ∀ i j, (F36.coxeterGraph M).Adj i j → d i ∣ d j ∨ d j ∣ d i) :
    Spec B (Arrow χ) where
  d := d
  m e := max (d e.val.1) (d e.val.2)
  src e := e.val.1
  tgt e := e.val.2
  atSrc e := embed (hd _) (lt_of_lt_of_le (hd _) (le_max_left _ _)) (by
    rcases le_total (d e.val.1) (d e.val.2) with h | h
    · rw [max_eq_right h]
      rcases hv _ _ e.property.1 with h' | h'
      · exact h'
      · exact (le_antisymm h (Nat.le_of_dvd (hd _) h')) ▸ dvd_refl _
    · rw [max_eq_left h])
  atTgt e := embed (hd _) (lt_of_lt_of_le (hd _) (le_max_right _ _)) (by
    rcases le_total (d e.val.1) (d e.val.2) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]
      rcases hv _ _ e.property.1 with h' | h'
      · exact (le_antisymm h (Nat.le_of_dvd (hd _) h')) ▸ dvd_refl _
      · exact h')

end P6Species

namespace P6Species

theorem hereditary_of_split {R H : Type} [Ring R] [IsSemisimpleRing R] [Ring H]
    (i : R →+* H) (d : H →+* R) (hd : ∀ r, d (i r) = r)
    (e : H) (he : e * e = e)
    (hs : ∀ h, e * h = i (d h) * e)
    (ht : ∀ h, h * (1 - e) = (1 - e) * i (d h))
    (P : Type) [AddCommGroup P] [Module H P] [Module.Projective H P]
    (Q : Submodule H P) : Module.Projective H Q := by
  have hcomm (r : R) : e * i r = i r * e := by rw [hs, hd]
  suffices ∀ (U : Type) [AddCommGroup U] [Module H U] (f : U →ₗ[H] Q),
      Function.Surjective f → ∃ g : Q →ₗ[H] U, f.comp g = LinearMap.id by
    exact Module.Projective.of_lifting_property'' (fun f h => this _ f h)
  intro U _ _ f hf
  letI : Module R P := Module.compHom P i
  letI : Module R Q := Module.compHom Q i
  letI : Module R U := Module.compHom U i
  let fR : U →ₗ[R] Q :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r v => map_smul f (i r) v }
  let incl : Q →ₗ[R] P :=
    { toFun := Q.subtype
      map_add' := map_add Q.subtype
      map_smul' := fun r q => map_smul Q.subtype (i r) q }
  obtain ⟨s, hsplit⟩ := IsSemisimpleModule.lifting_property fR hf (LinearMap.id : Q →ₗ[R] Q)
  obtain ⟨u, hu⟩ := IsSemisimpleModule.extension_property incl Q.subtype_injective s
  have hsf (q : Q) : f (s q) = q := LinearMap.congr_fun hsplit q
  have hue (q : Q) : u (e • (q : P)) = s (e • q) := LinearMap.congr_fun hu (e • q)
  let pr : U →ₗ[R] U :=
    { toFun := fun z => e • z
      map_add' := smul_add e
      map_smul' := by
        intro r z
        change e • (i r • z) = i r • (e • z)
        rw [← mul_smul, hcomm, mul_smul] }
  letI : Module H (LinearMap.range pr) := Module.compHom _ d
  let p : U →ₗ[H] LinearMap.range pr :=
    { toFun := fun z => ⟨pr z, ⟨z, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add pr x y)
      map_smul' := by
        intro h z
        apply Subtype.ext
        change e • (h • z) = i (d h) • (e • z)
        rw [← mul_smul, hs, mul_smul] }
  have hp : Function.Surjective p := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  let G : P →ₗ[H] LinearMap.range pr :=
    { toFun := fun z => p (u (e • z))
      map_add' := by intro x y; rw [smul_add, map_add, map_add]
      map_smul' := by
        intro h z
        change p (u (e • (h • z))) = h • p (u (e • z))
        rw [← mul_smul, hs, mul_smul]
        change p (u (d h • (e • z))) = h • p (u (e • z))
        rw [map_smul]
        apply Subtype.ext
        exact map_smul pr (d h) (u (e • z)) }
  obtain ⟨L, hL⟩ := Module.projective_lifting_property p G hp
  have hL' (q : Q) : e • L (q : P) = e • s (e • q) := by
    rw [← hue]
    exact congrArg Subtype.val (LinearMap.congr_fun hL (q : P))
  let b : Q →ₗ[H] Q := LinearMap.id - f.comp (L.comp Q.subtype)
  have hb (q : Q) : (1 - e) • b q = b q := by
    suffices e • b q = 0 by rw [sub_smul, one_smul, this, sub_zero]
    change e • (q - f (L q)) = 0
    rw [smul_sub, ← map_smul, hL', map_smul, hsf, ← mul_smul, he, sub_self]
  have hb' (h : H) (q : Q) : b (h • q) = d h • b q := by
    rw [map_smul, ← hb q]
    change h • ((1 - e) • b q) = i (d h) • ((1 - e) • b q)
    have comm : i (d h) * (1 - e) = (1 - e) * i (d h) := by
      rw [mul_sub, sub_mul, one_mul, mul_one, hcomm]
    rw [← mul_smul, ht, ← mul_smul (i (d h)), comm]
  let c : Q →ₗ[H] U :=
    { toFun := fun q => (1 - e) • s (b q)
      map_add' := by intro x y; rw [map_add, map_add, smul_add]
      map_smul' := by
        intro h q
        change (1 - e) • s (b (h • q)) = h • ((1 - e) • s (b q))
        rw [hb', map_smul]
        change (1 - e) • (i (d h) • s (b q)) = h • ((1 - e) • s (b q))
        rw [← mul_smul, ← mul_smul, ht] }
  refine ⟨L.comp Q.subtype + c, ?_⟩
  apply LinearMap.ext
  intro q
  change f (L q + (1 - e) • s (b q)) = q
  rw [map_add, map_smul, hsf, hb]
  change f (L q) + (q - f (L q)) = q
  abel

end P6Species

/-!
## Applying heredity to the algebra of a bipartite species

In Spec.hered take the diagonal product as semisimple retract.
The source idempotent has coefficient one on false vertices and
zero on true vertices. The multiplication formula Spec.arrow_product
kills an arrow multiplied on the left by this idempotent or on the
right by its complement. The diagonal entries commute. This proves
the hypotheses of hereditary_of_split for the actual algebra.
-/

namespace P6Species.Spec

variable {B E : Type} (S : Spec B E)

theorem arrow_product (x y : S.H) (e : E) :
    (x * y).snd e = S.atTgt e (x.fst (S.tgt e)) * y.snd e +
      S.atSrc e (y.fst (S.src e)) * x.snd e := rfl

theorem hered [Finite B] (col : B → Bool)
    (hc : ∀ a, col (S.src a) = false ∧ col (S.tgt a) = true)
    (P : Type) [AddCommGroup P] [Module S.H P] [Module.Projective S.H P]
    (Q : Submodule S.H P) : Module.Projective S.H Q := by
  let i : S.D →+* S.H := TrivSqZeroExt.inlHom S.D S.A
  let d : S.H →+* S.D := (TrivSqZeroExt.fstHom k S.D S.A).toRingHom
  let srcDiag : S.D := fun v => if col v then 0 else 1
  have idemp : srcDiag * srcDiag = srcDiag := by
    funext v
    simp only [Pi.mul_apply, srcDiag]
    split <;> simp
  have eqs (a : E) : srcDiag (S.src a) = 1 := by simp [srcDiag, (hc a).1]
  have eqt (a : E) : srcDiag (S.tgt a) = 0 := by simp [srcDiag, (hc a).2]
  refine hereditary_of_split i d (fun _ => rfl) (i srcDiag)
    (by rw [← map_mul, idemp]) ?_ ?_ P Q
  · intro x
    apply TrivSqZeroExt.ext
    · exact mul_comm srcDiag x.fst
    · funext a
      rw [S.arrow_product, S.arrow_product]
      change S.atTgt a (srcDiag (S.tgt a)) * x.snd a +
        S.atSrc a (x.fst (S.src a)) * 0 =
        S.atTgt a (x.fst (S.tgt a)) * 0 + S.atSrc a (srcDiag (S.src a)) * 0
      simp [eqt]
  · intro x
    rw [← map_one i, ← map_sub]
    apply TrivSqZeroExt.ext
    · exact mul_comm x.fst (1 - srcDiag)
    · funext a
      rw [S.arrow_product, S.arrow_product]
      change S.atTgt a (x.fst (S.tgt a)) * 0 +
        S.atSrc a ((1 - srcDiag : S.D) (S.src a)) * x.snd a =
        S.atTgt a ((1 - srcDiag : S.D) (S.tgt a)) * 0 + S.atSrc a (x.fst (S.src a)) * 0
      simp [eqs]

end P6Species.Spec

namespace P6Species
variable {B W : Type} [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
theorem unitProof_P6Species [Finite B] (hc : P6V.IsCryst M) :
    ∃ (S : Spec B (Arrow χ)) (t : B → ℝ),
      (∀ i, 0 < t i) ∧ (∀ i, t i ^ 2 = (Module.finrank k (K (S.d i)) : ℝ)) ∧
      (∀ e, S.src e = e.val.1 ∧ S.tgt e = e.val.2 ∧
        χ.colour (S.src e) = false ∧ χ.colour (S.tgt e) = true ∧
        Module.finrank k (K (S.m e)) = max (S.d (S.src e)) (S.d (S.tgt e))) ∧
      (∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
        2 * t i * t j * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j)) ∧
      Module.Finite k S.H ∧
      ∀ (P : Type) [AddCommGroup P] [Module S.H P] [Module.Projective S.H P]
        (Q : Submodule S.H P), Module.Projective S.H Q := by
  obtain ⟨d, t, ht, hd, hv, he⟩ := P6SCALE.unitProof_P6SCALE χ hc
  have pos : ∀ i, 0 < d i := by
    intro i
    have hh : 0 < (d i : ℝ) := by rw [← hd]; exact sq_pos_of_pos (ht i)
    exact_mod_cast hh
  refine ⟨mkSpecies χ d pos hv, t, ht, ?_, ?_, he, inferInstance, ?_⟩
  · intro i
    change t i ^ 2 = (Module.finrank k (K (d i)) : ℝ)
    rw [GaloisField.finrank 2 (pos i).ne', hd]
  · intro e
    refine ⟨rfl, rfl, e.property.2, ?_, ?_⟩
    · have h := F16.Glue.colour_ne_of_adj χ e.property.1
      rw [e.property.2] at h
      exact Bool.eq_true_of_not_eq_false (Ne.symm h)
    · exact GaloisField.finrank 2 (lt_of_lt_of_le (pos _) (le_max_left _ _)).ne'

  · apply Spec.hered _ χ.colour
    intro a
    refine ⟨a.property.2, ?_⟩
    have h := F16.Glue.colour_ne_of_adj χ a.property.1
    rw [a.property.2] at h
    exact Bool.eq_true_of_not_eq_false (Ne.symm h)

end P6Species
end

noncomputable section
namespace P6Species.Spec
open CategoryTheory
open scoped ModuleCat.Algebra

variable {B E : Type} (S : Spec B E)

def vertex (v : B) : S.H →ₐ[k] K (S.d v) :=
  (Pi.evalAlgHom k (fun i => K (S.d i)) v).comp (TrivSqZeroExt.fstHom k S.D S.A)

theorem vertex_surj (v : B) : Function.Surjective (S.vertex v) := by
  classical
  intro c
  refine ⟨TrivSqZeroExt.inl (Pi.single v c : S.D), ?_⟩
  change (Pi.single v c : S.D) v = c
  simp

def simple (v : B) : ModuleCat.{0} S.H :=
  letI : Module S.H (K (S.d v)) := Module.compHom _ (S.vertex v).toRingHom
  ModuleCat.of S.H (K (S.d v))

def read (v : B) (x : S.simple v) : K (S.d v) := x
def write (v : B) (x : K (S.d v)) : S.simple v := x

theorem finite_simple (v : B) : Module.Finite S.H (S.simple v) := by
  haveI : Finite (S.simple v) := by change Finite (K (S.d v)); infer_instance
  infer_instance

theorem isSimple (v : B) : IsSimpleModule S.H (S.simple v) := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  constructor
  · change Nontrivial (K (S.d v))
    infer_instance
  intro x hx y
  change (S.read v x) ≠ 0 at hx
  obtain ⟨h, eq⟩ := S.vertex_surj v (S.read v y / S.read v x)
  refine ⟨h, ?_⟩
  change S.vertex v h * (S.read v x) = S.read v y
  rw [eq, div_mul_cancel₀ _ hx]

def mult (v : B) (c : K (S.d v)) : S.simple v ⟶ S.simple v :=
  ModuleCat.ofHom (X := S.simple v) (Y := S.simple v)
    ({ toFun := fun x => S.write v (S.read v x * c)
       map_add' := fun x y => add_mul (S.read v x) (S.read v y) c
       map_smul' := fun h x => mul_assoc (S.vertex v h) (S.read v x) c } :
      S.simple v →ₗ[S.H] S.simple v)

def endEquiv (v : B) : (S.simple v ⟶ S.simple v) ≃ₗ[k] K (S.d v) where
  toFun f := f.hom (1 : K (S.d v))
  invFun := S.mult v
  map_add' _ _ := rfl
  map_smul' c f := by
    change S.vertex v (algebraMap k S.H c) * (S.read v (f.hom (S.write v 1))) =
      c • (S.read v (f.hom (S.write v 1)))
    rw [AlgHom.commutes, Algebra.smul_def]
  right_inv c := one_mul c
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨h, hx⟩ := S.vertex_surj v (S.read v x)
    have eq : h • (show S.simple v from (1 : K (S.d v))) = x := by
      change S.vertex v h * 1 = (S.read v x)
      rw [hx, mul_one]
    have he := map_smul f.hom h (show S.simple v from (1 : K (S.d v)))
    rw [eq] at he
    change (f.hom x : K (S.d v)) = S.vertex v h * S.read v (f.hom (S.write v 1)) at he
    rw [hx] at he
    exact he.symm

theorem simple_degree (v : B) :
    Module.finrank k (S.simple v ⟶ S.simple v) = Module.finrank k (K (S.d v)) :=
  (S.endEquiv v).finrank_eq

end P6Species.Spec
end

/-!
## Exhaustion of simple modules

1. On a simple module X, suppose an element a with zero diagonal
   has a nonzero value a x. Then a x generates X and x = h (a x)
   for some h. But a h a is zero by the square-zero multiplication.
   Hence a kills X. The action depends only on the diagonal.
2. The singleton diagonals at the vertices add to one. One of them
   acts nontrivially on any fixed nonzero x. Send a field element
   to its singleton diagonal acting on x. This is H-linear by step 1
   and Pi.single_mul_right. It is nonzero and therefore bijective
   by LinearMap.bijective_of_ne_zero. Its inverse gives all_simple.
-/

noncomputable section
namespace P6Species.Spec
open CategoryTheory
variable {B E : Type} (S : Spec B E)

theorem kill (X : ModuleCat.{0} S.H) (hX : IsSimpleModule S.H X)
    (a : S.H) (ha : a.fst = 0) (x : X) : a • x = 0 := by
  by_contra ne
  obtain ⟨h, hh⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp hX).2 (a • x) ne x
  change h • (a • x) = x at hh
  have hz : a * (h * a) = 0 := by
    apply TrivSqZeroExt.ext
    · simp [ha]
    · simp [ha]
  apply ne
  calc
    a • x = a • (h • (a • x)) := congrArg (a • ·) hh.symm
    _ = 0 := by rw [← mul_smul h, ← mul_smul, hz, zero_smul]

theorem eq_action (X : ModuleCat.{0} S.H) (hX : IsSimpleModule S.H X)
    (a b : S.H) (hab : a.fst = b.fst) (x : X) : a • x = b • x := by
  have h := S.kill X hX (a - b) (by rw [TrivSqZeroExt.fst_sub, hab, sub_self]) x
  rw [sub_smul] at h
  exact sub_eq_zero.mp h

theorem all_simple [Finite B] (X : ModuleCat.{0} S.H) (hX : IsSimpleModule S.H X) :
    ∃ v, Nonempty (X ≅ S.simple v) := by
  classical
  letI := Fintype.ofFinite B
  letI := hX
  haveI := hX.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let j := TrivSqZeroExt.inlHom S.D S.A
  have hsum : ∑ v : B, j (Pi.single v 1) = 1 := by
    rw [← map_sum]
    suffices ∑ v : B, (Pi.single v 1 : S.D) = 1 by rw [this, map_one]
    funext w
    rw [Finset.sum_apply, Finset.sum_eq_single w]
    · simp
    · intro v _ hne
      exact Pi.single_eq_of_ne hne.symm _
    · simp
  obtain ⟨v, hv⟩ : ∃ v : B, j (Pi.single v 1) • x ≠ 0 := by
    by_contra! h
    apply hx
    calc
      x = (∑ v : B, j (Pi.single v 1)) • x := by rw [hsum, one_smul]
      _ = 0 := by rw [Finset.sum_smul]; simp [h]
  let f : S.simple v →ₗ[S.H] X :=
    { toFun := fun c => j (Pi.single v (S.read v c)) • x
      map_add' := by
        intro c d
        change j (Pi.single v (S.read v c + S.read v d)) • x = _
        rw [Pi.single_add, map_add, add_smul]
      map_smul' := by
        intro a c
        change j (Pi.single v (a.fst v * S.read v c)) • x =
          a • (j (Pi.single v (S.read v c)) • x)
        rw [← mul_smul]
        apply S.eq_action X hX
        exact Pi.single_mul_right (f := a.fst) (i := v) (S.read v c) }
  have hf : f ≠ 0 := fun hz => hv (LinearMap.congr_fun hz (S.write v 1))
  haveI := S.isSimple v
  exact ⟨v, ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm.toModuleIso⟩⟩

end P6Species.Spec
end

noncomputable section
namespace P6Species.Spec
variable {B E : Type} [DecidableEq B] (S : Spec B E)

def corner (v : B) (c : K (S.d v)) : S.H :=
  TrivSqZeroExt.inl (Pi.single v c : S.D)

theorem corner_add (v : B) (c d : K (S.d v)) :
    S.corner v (c + d) = S.corner v c + S.corner v d := by
  unfold corner
  rw [Pi.single_add, TrivSqZeroExt.inl_add]

theorem corner_mul (v : B) (c d : K (S.d v)) :
    S.corner v (c * d) = S.corner v c * S.corner v d := by
  unfold corner
  rw [Pi.single_mul, TrivSqZeroExt.inl_mul_inl]

theorem corner_zero (v : B) : S.corner v 0 = 0 := by
  simp [corner]

def node (X : ModuleCat.{0} S.H) (v : B) : AddSubgroup X where
  carrier := {x | S.corner v 1 • x = x}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change S.corner v 1 • x = x at hx
    change S.corner v 1 • y = y at hy
    exact (smul_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := by
    intro x hx
    change S.corner v 1 • x = x at hx
    exact (smul_neg _ x).trans (congrArg Neg.neg hx)

theorem fixed {X : ModuleCat.{0} S.H} {v : B} (x : S.node X v) :
    S.corner v 1 • (x : X) = (x : X) := x.property

def project (X : ModuleCat.{0} S.H) (v : B) (x : X) : S.node X v :=
  ⟨S.corner v 1 • x, by
    change S.corner v 1 • (S.corner v 1 • x) = S.corner v 1 • x
    rw [← mul_smul, ← S.corner_mul, one_mul]⟩

instance nodeModule (X : ModuleCat.{0} S.H) (v : B) : Module (K (S.d v)) (S.node X v) where
  smul c x := ⟨S.corner v c • (x : X), by
    change S.corner v 1 • (S.corner v c • (x : X)) = S.corner v c • (x : X)
    rw [← mul_smul, ← S.corner_mul, one_mul]⟩
  one_smul x := Subtype.ext (S.fixed x)
  mul_smul c d x := by
    apply Subtype.ext
    change S.corner v (c * d) • (x : X) = S.corner v c • (S.corner v d • (x : X))
    rw [S.corner_mul, mul_smul]
  smul_zero c := Subtype.ext (smul_zero (S.corner v c))
  smul_add c x y := Subtype.ext (smul_add (S.corner v c) (x : X) (y : X))
  add_smul c d x := by
    apply Subtype.ext
    change S.corner v (c + d) • (x : X) = S.corner v c • (x : X) + S.corner v d • (x : X)
    rw [S.corner_add, add_smul]
  zero_smul x := by
    apply Subtype.ext
    change S.corner v 0 • (x : X) = 0
    rw [S.corner_zero, zero_smul]

theorem node_smul {X : ModuleCat.{0} S.H} {v : B} (c : K (S.d v)) (x : S.node X v) :
    ((c • x : S.node X v) : X) = S.corner v c • (x : X) := rfl

variable {X Y Z : ModuleCat.{0} S.H}

def nodeMap (v : B) (f : X →ₗ[S.H] Y) : S.node X v →ₗ[K (S.d v)] S.node Y v where
  toFun x := ⟨f x, by
    change S.corner v 1 • f (x : X) = f x
    rw [← map_smul, S.fixed]⟩
  map_add' x y := Subtype.ext (map_add f (x : X) (y : X))
  map_smul' c x := Subtype.ext (map_smul f (S.corner v c) (x : X))

theorem nodeMap_injective (v : B) (f : X →ₗ[S.H] Y) (hf : Function.Injective f) :
    Function.Injective (S.nodeMap v f) := by
  intro x y eq
  exact Subtype.ext (hf (congrArg Subtype.val eq))

theorem nodeMap_surjective (v : B) (f : X →ₗ[S.H] Y) (hf : Function.Surjective f) :
    Function.Surjective (S.nodeMap v f) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  refine ⟨S.project X v x, Subtype.ext ?_⟩
  change f (S.corner v 1 • x) = (y : Y)
  rw [map_smul, hx, S.fixed]

theorem nodeMap_exact (v : B) (f : X →ₗ[S.H] Y) (g : Y →ₗ[S.H] Z)
    (he : Function.Exact f g) : Function.Exact (S.nodeMap v f) (S.nodeMap v g) := by
  intro y
  constructor
  · intro hy
    have hg : g y = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (he y).mp hg
    refine ⟨S.project X v x, Subtype.ext ?_⟩
    change f (S.corner v 1 • x) = (y : Y)
    rw [map_smul, hx, S.fixed]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((he (f x)).mpr ⟨x, rfl⟩)

def dimv (X : ModuleCat.{0} S.H) (v : B) : ℕ :=
  Module.finrank (K (S.d v)) (S.node X v)

theorem add [Finite B] [Finite E] (X Y Z : ModuleCat.{0} S.H) (hY : Module.Finite S.H Y)
    (f : X →ₗ[S.H] Y) (g : Y →ₗ[S.H] Z) (hf : Function.Injective f)
    (hg : Function.Surjective g) (he : Function.Exact f g) :
    S.dimv Y = S.dimv X + S.dimv Z := by
  haveI : Finite S.H := by change Finite (S.D × S.A); infer_instance
  haveI : Finite Y := Module.finite_of_finite S.H
  funext v
  have h := (S.nodeMap v g).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (S.nodeMap_surjective v g hg), finrank_top,
    LinearMap.exact_iff.mp (S.nodeMap_exact v f g he),
    LinearMap.finrank_range_of_inj (S.nodeMap_injective v f hf), add_comm] at h
  exact h.symm

theorem corner_simple (v i : B) (c : K (S.d v)) (x : S.simple i) :
    S.read i (S.corner v c • x) = (Pi.single v c : S.D) i * S.read i x := rfl

def nodeSimpleEquiv (i : B) : S.node (S.simple i) i ≃ₗ[K (S.d i)] K (S.d i) where
  toFun x := S.read i x
  invFun c := ⟨S.write i c, by
    change S.corner i 1 • S.write i c = S.write i c
    change S.read i (S.corner i 1 • S.write i c) = c
    rw [S.corner_simple, Pi.single_eq_same, one_mul]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' c x := by
    change S.read i (S.corner i c • (x : S.simple i)) = c * S.read i x
    rw [S.corner_simple, Pi.single_eq_same]
  left_inv _ := rfl
  right_inv _ := rfl

theorem dimv_simple (i : B) : S.dimv (S.simple i) = Pi.single i 1 := by
  funext v
  by_cases h : v = i
  · subst v
    unfold dimv
    rw [(S.nodeSimpleEquiv i).finrank_eq, Module.finrank_self, Pi.single_eq_same]
  · have hz (x : S.node (S.simple i) v) : x = 0 := by
      apply Subtype.ext
      have q := S.corner_simple v i 1 x
      rw [S.fixed, Pi.single_eq_of_ne (Ne.symm h), zero_mul] at q
      exact q
    haveI : Subsingleton (S.node (S.simple i) v) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    rw [Pi.single_eq_of_ne h]
    exact Module.finrank_zero_of_subsingleton

/-!
Restriction preserves identity, composition and addition by evaluation
on elements. Projection is natural since a module homomorphism respects
the idempotent action. The projections sum to the identity because the
singleton coordinates of the diagonal sum to one.
-/

theorem nodeMap_id (v : B) (X : ModuleCat.{0} S.H) :
    S.nodeMap v (LinearMap.id : X →ₗ[S.H] X) = LinearMap.id := rfl

theorem nodeMap_comp (v : B) (f : X →ₗ[S.H] Y) (g : Y →ₗ[S.H] Z) :
    S.nodeMap v (g.comp f) = (S.nodeMap v g).comp (S.nodeMap v f) := rfl

theorem nodeMap_add (v : B) (f g : X →ₗ[S.H] Y) :
    S.nodeMap v (f + g) = S.nodeMap v f + S.nodeMap v g := rfl

theorem nodeMap_project (v : B) (f : X →ₗ[S.H] Y) (x : X) :
    S.nodeMap v f (S.project X v x) = S.project Y v (f x) :=
  Subtype.ext (map_smul f (S.corner v 1) x)

theorem finite_node [Finite B] [Finite E] (X : ModuleCat.{0} S.H) (hX : Module.Finite S.H X)
    (v : B) : Module.Finite (K (S.d v)) (S.node X v) := by
  haveI : Finite S.H := by change Finite (S.D × S.A); infer_instance
  haveI : Finite X := Module.finite_of_finite S.H
  infer_instance

theorem sum_corner [Fintype B] : (∑ v : B, S.corner v 1) = 1 := by
  let j := TrivSqZeroExt.inlHom S.D S.A
  change (∑ v : B, j (Pi.single v 1)) = 1
  rw [← map_sum]
  suffices ∑ v : B, (Pi.single v 1 : S.D) = 1 by rw [this, map_one]
  funext w
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · simp
  · intro v _ hne
    exact Pi.single_eq_of_ne hne.symm _
  · simp

theorem sum_project [Fintype B] (X : ModuleCat.{0} S.H) (x : X) :
    (∑ v : B, (S.project X v x : X)) = x := by
  change (∑ v : B, S.corner v 1 • x) = x
  rw [← Finset.sum_smul, S.sum_corner, one_smul]

end P6Species.Spec
end

namespace P6FAMILY
open F1 F16 P6HLAY P6P34.Alternating P6Species CategoryTheory Classical
open scoped ModuleCat.Algebra
set_option maxHeartbeats 2000000
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
  {E : Type} [Finite E] (S : Spec B E) (t : B → ℝ)

structure Family where
  obj : {x // x ∈ positiveRoots cs} → ModuleCat.{0} S.H
  finite : ∀ x, Module.Finite S.H (obj x)
  indec : ∀ x, IndecMod (obj x)
  rigid : ∀ x, ExtZero (obj x) (obj x)
  covers : ∀ X : ModuleCat.{0} S.H, Module.Finite S.H X → IndecMod X →
    ∃ x, Nonempty (X ≅ obj x)
  ray : ∀ x, ∃ u : ℝ, 0 < u ∧ P6RAY.OnRay t x.val u (S.dimv (obj x))

def Resolution : Prop :=
  ∀ (N X P0 P1 : ModuleCat.{0} S.H), Module.Finite S.H N → Module.Finite S.H X →
    Module.Finite S.H P0 → Module.Finite S.H P1 → Module.Projective S.H P0 →
    Module.Projective S.H P1 → ∀ (f : P1 →ₗ[S.H] P0) (g : P0 →ₗ[S.H] N),
    Function.Injective f → Function.Surjective g → Function.Exact f g →
      (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
        = ∑ i, ∑ j, (S.dimv N i : ℤ) * (S.dimv X j : ℤ) * P6SCALE.euler χ S.d i j

variable {S t χ}

noncomputable def Family.extend (F : Family (cs := cs) S t) (x : B →₀ ℝ) : ModuleCat.{0} S.H :=
  if h : x ∈ positiveRoots cs then F.obj ⟨x,h⟩ else ModuleCat.of S.H (Fin 0 → S.H)

theorem Family.at_pos (F : Family (cs := cs) S t) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    F.extend x = F.obj ⟨x,hx⟩ := dif_pos hx

theorem dimv_iso {X Y : ModuleCat.{0} S.H} (hy : Module.Finite S.H Y)
    (e : X ≃ₗ[S.H] Y) : S.dimv X = S.dimv Y := by
  let Z := ModuleCat.of S.H (Fin 0 → S.H)
  let g : Y →ₗ[S.H] Z := 0
  have hg : Function.Surjective g := fun _ => ⟨0, funext fun i => Fin.elim0 i⟩
  have he : Function.Exact e.toLinearMap g := fun y =>
    ⟨fun _ => e.surjective y, fun _ => rfl⟩
  have hid : Function.Exact (LinearMap.id : Y →ₗ[S.H] Y) g := fun y =>
    ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  exact add_right_cancel ((S.add X Y Z hy e.toLinearMap g e.injective hg he).symm.trans
    (S.add Y Y Z hy LinearMap.id g Function.injective_id hg hid))

theorem same_ray {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hxy : u • x = v • y) : x = y := by
  let G := F16.CoxeterMatrix.geometricForm M
  have norm : ∀ z ∈ positiveRoots cs, G z z = 1 := by
    rintro _ ⟨⟨w, j, rfl⟩, _⟩
    exact F16.Glue.geometricForm_root_self cs w j
  have hs : u * u = v * v := by
    calc
      u * u = G (u • x) (u • x) := by
        rw [map_smul, map_smul, LinearMap.smul_apply, norm x hx]
        simp [smul_eq_mul]
      _ = G (v • y) (v • y) := by rw [hxy]
      _ = v * v := by
        rw [map_smul, map_smul, LinearMap.smul_apply, norm y hy]
        simp [smul_eq_mul]
  have uv : u = v := by
    have z : (u - v) * (u + v) = 0 := by nlinarith only [hs]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (add_pos hu hv).ne')
  rw [← uv] at hxy
  exact smul_right_injective _ hu.ne' hxy

theorem simple_match (F : Family (cs := cs) S t) (ht : ∀ i, 0 < t i) (i : B) :
    Nonempty (S.simple i ≅ F.extend (simpleRoot i)) := by
  haveI : IsSimpleModule S.H (S.simple i) := S.isSimple i
  have ii : IndecMod (S.simple i) := by
    refine ⟨IsSimpleModule.nontrivial S.H (S.simple i), ?_⟩
    intro p q hpq
    rcases eq_bot_or_eq_top p with eq | eq
    · exact Or.inl eq
    · exact Or.inr (by simpa [eq] using hpq.disjoint.eq_bot)
  obtain ⟨⟨x,hx⟩,⟨e⟩⟩ := F.covers _ (S.finite_simple i) ii
  have hm := dimv_iso (S := S) (F.finite ⟨x,hx⟩) e.toLinearEquiv
  obtain ⟨u,hu,ray⟩ := F.ray ⟨x,hx⟩
  have hxy : u • x = t i • simpleRoot i := by
    ext j
    change u * x j = t i * simpleRoot i j
    rw [← show (S.dimv (F.obj ⟨x,hx⟩) j : ℝ) * t j = u * x j from ray j, ← hm, S.dimv_simple]
    by_cases eq : i = j
    · subst j
      simp [simpleRoot]
    · simp [simpleRoot,eq,Ne.symm eq]
  have he := same_ray hx (srpos (cs := cs) i) hu (ht i) hxy
  subst x
  rw [F.at_pos (srpos (cs := cs) i)]
  exact ⟨e⟩

theorem end_rank {H : Type} [Ring H] [Algebra k H] {X Y : ModuleCat.{0} H}
    (e : X ≃ₗ[H] Y) : Module.finrank k (X ⟶ X) = Module.finrank k (Y ⟶ Y) := by
  let u : (X ⟶ X) ≃ₗ[k] (X →ₗ[H] X) := ModuleCat.homLinearEquiv
  let v : (Y ⟶ Y) ≃ₗ[k] (Y →ₗ[H] Y) := ModuleCat.homLinearEquiv
  let a : (X →ₗ[H] X) ≃ₗ[k] (Y →ₗ[H] Y) :=
    { toFun := fun f => e.toLinearMap.comp (f.comp e.symm.toLinearMap)
      invFun := fun f => e.symm.toLinearMap.comp (f.comp e.toLinearMap)
      left_inv := by
        intro f
        ext x
        change e.symm (e (f (e.symm (e x)))) = f x
        rw [e.symm_apply_apply, e.symm_apply_apply]
      right_inv := by
        intro f
        ext x
        change e (e.symm (f (e (e.symm x)))) = f x
        rw [e.apply_symm_apply, e.apply_symm_apply]
      map_add' := by
        intro f g
        ext y
        exact map_add e (f (e.symm y)) (g (e.symm y))
      map_smul' := by
        intro c f
        ext y
        exact map_smul (e.restrictScalars k) c (f (e.symm y)) }
  exact (u.trans (a.trans v.symm)).finrank_eq

variable (χ S t)

noncomputable def data (hirr : IsIrreducible M)
    (her : IsHeredRing S.H) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (F : Family (cs := cs) S t) (index : Resolution χ S) : RootData χ := by
  have matchSimple := simple_match F ht
  have finite : ∀ x ∈ positiveRoots cs, Module.Finite S.H (F.extend x) := by
    intro x hx
    rw [F.at_pos hx]
    exact F.finite _
  refine P6SIGNS.build χ hirr k her F.extend finite ?_ ?_ S.dimv t S.d hs ?_ index he
    ?_ ?_ ?_ ?_ S.add ht ?_
  · intro x hx
    rw [F.at_pos hx]
    exact F.indec _
  · intro X fx ix
    obtain ⟨x,hx⟩ := F.covers X fx ix
    refine ⟨x.val,x.property,?_⟩
    rw [F.at_pos x.property]
    exact hx
  · intro x hx
    rw [F.at_pos hx]
    exact F.ray ⟨x,hx⟩
  · intro x hx
    rw [F.at_pos hx]
    exact F.rigid _
  · intro i
    obtain ⟨e⟩ := matchSimple i
    haveI : IsSimpleModule S.H (S.simple i) := S.isSimple i
    exact IsSimpleModule.congr e.toLinearEquiv.symm
  · intro X hX
    obtain ⟨i,⟨e⟩⟩ := S.all_simple X hX
    obtain ⟨u⟩ := matchSimple i
    exact ⟨i,⟨e.trans u⟩⟩
  · intro i
    obtain ⟨e⟩ := matchSimple i
    exact (dimv_iso (S := S) (S.finite_simple i) e.toLinearEquiv.symm).trans (S.dimv_simple i)
  · intro i
    obtain ⟨e⟩ := matchSimple i
    have hi : 0 < (S.d i : ℝ) := by rw [← hs]; exact sq_pos_of_pos (ht i)
    have hp : 0 < S.d i := by exact_mod_cast hi
    rw [← end_rank e.toLinearEquiv, S.simple_degree]
    exact (GaloisField.finrank 2 hp.ne').symm

theorem dictionary (hirr : IsIrreducible M)
    (her : IsHeredRing S.H) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (F : Family (cs := cs) S t) (index : Resolution χ S) :
    ∃ h : HerdModel χ, P6P34.PROP34 h := by
  letI : Nonempty B := hirr.1
  exact (data χ S t hirr her ht hs he F index).realize

end P6FAMILY

namespace P6PROJECTIVE
open CategoryTheory P6HLAY
open scoped ModuleCat.Algebra
variable {B : Type} (k : Type) [Field k] {H : Type} [Ring H] [Algebra k H] [Module.Finite k H]
variable {P Q X : ModuleCat.{0} H}

theorem simple_quotient {S : B → ModuleCat.{0} H}
    (allS : ∀ Z : ModuleCat.{0} H, IsSimpleModule H Z → ∃ i, Nonempty (Z ≅ S i))
    (fp : Module.Finite H P) (np : Nontrivial P) :
    ∃ i, ∃ f : P →ₗ[H] S i, Function.Surjective f := by
  letI := fp
  letI := np
  obtain ⟨m,hm,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule H P)).resolve_left bot_ne_top
  obtain ⟨i,⟨e⟩⟩ := allS (ModuleCat.of H (P ⧸ m)) (isSimpleModule_iff_isCoatom.mpr hm)
  exact ⟨i,e.toLinearEquiv.toLinearMap.comp m.mkQ,e.toLinearEquiv.surjective.comp m.mkQ_surjective⟩

theorem retract {S : ModuleCat.{0} H} (pp : Module.Projective H P)
    (pq : Module.Projective H Q) (q : Q →ₗ[H] S) (hq : Function.Surjective q)
    (top : ∀ a : Q →ₗ[H] Q, q.comp a = q → a = LinearMap.id)
    (f : P →ₗ[H] S) (hf : Function.Surjective f) :
    ∃ (p : P →ₗ[H] Q) (s : Q →ₗ[H] P), p.comp s = LinearMap.id := by
  letI := pp
  letI := pq
  obtain ⟨p,hp⟩ := Module.projective_lifting_property q f hq
  obtain ⟨s,hs⟩ := Module.projective_lifting_property f q hf
  exact ⟨p,s,top _ (by rw [← LinearMap.comp_assoc, hp, hs])⟩

theorem hom_split (fp : Module.Finite H P) (fq : Module.Finite H Q)
    (fx : Module.Finite H X) (p : P →ₗ[H] Q) (s : Q →ₗ[H] P)
    (hs : p.comp s = LinearMap.id) :
    Module.finrank k (P ⟶ X) =
      Module.finrank k ((ModuleCat.of H (LinearMap.ker p)) ⟶ X) + Module.finrank k (Q ⟶ X) := by
  let K := ModuleCat.of H (LinearMap.ker p)
  let i : K →ₗ[H] P := (LinearMap.ker p).subtype
  let r : P →ₗ[H] K := (LinearMap.id - s.comp p).codRestrict (LinearMap.ker p) (by
    intro x
    change p (x - s (p x)) = 0
    rw [map_sub, show p (s (p x)) = p x from DFunLike.congr_fun hs (p x), sub_self])
  let j : (Q →ₗ[H] X) →ₗ[k] (P →ₗ[H] X) :=
    { toFun := fun u => u.comp p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let a : (P →ₗ[H] X) →ₗ[k] (K →ₗ[H] X) :=
    { toFun := fun u => u.comp i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Function.Injective j := by
    intro u v h
    have eq : u.comp p = v.comp p := h
    have hh := congrArg (fun z : P →ₗ[H] X => z.comp s) eq
    change (u.comp p).comp s = (v.comp p).comp s at hh
    simpa only [LinearMap.comp_assoc, hs, LinearMap.comp_id] using hh
  have sur : Function.Surjective a := by
    intro u
    refine ⟨u.comp r, LinearMap.ext (fun x => ?_)⟩
    change u (r (i x)) = u x
    apply congrArg u
    apply Subtype.ext
    change (x.val - s (p x.val)) = x.val
    rw [show p x.val = 0 from x.property, map_zero, sub_zero]
  have eq : LinearMap.ker a = LinearMap.range j := by
    ext u
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨u.comp s, LinearMap.ext (fun x => ?_)⟩
      have h0 := DFunLike.congr_fun h (r x)
      change u (x - s (p x)) = 0 at h0
      rw [map_sub,sub_eq_zero] at h0
      exact h0.symm
    · rintro ⟨v,rfl⟩
      apply LinearMap.ext
      intro x
      change v (p x.val) = 0
      rw [show p x.val = 0 from x.property, map_zero]
  letI := P6SIGNTEST.finite_hom k P X fp fx
  letI := P6SIGNTEST.finite_hom k Q X fq fx
  have b := a.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top,eq,LinearMap.finrank_range_of_inj inj] at b
  let eP : (P ⟶ X) ≃ₗ[k] (P →ₗ[H] X) := ModuleCat.homLinearEquiv
  let eK : (K ⟶ X) ≃ₗ[k] (K →ₗ[H] X) := ModuleCat.homLinearEquiv
  let eQ : (Q ⟶ X) ≃ₗ[k] (Q →ₗ[H] X) := ModuleCat.homLinearEquiv
  rw [eP.finrank_eq,eK.finrank_eq,eQ.finrank_eq]
  exact b.symm
end P6PROJECTIVE

namespace P6PROJECTIVE
open CategoryTheory P6HLAY
open scoped ModuleCat.Algebra
variable {B : Type} [Fintype B] (k : Type) [Field k] {H : Type} [Ring H] [Algebra k H] [Module.Finite k H]
variable (dimv : ModuleCat.{0} H → B → ℕ) (ev : B → B → ℤ)

def pairing (n m : B → ℕ) : ℤ := ∑ i, ∑ j, (n i : ℤ) * (m j : ℤ) * ev i j

theorem add_pair (n m u : B → ℕ) :
    pairing ev (n + m) u = pairing ev n u + pairing ev m u := by
  simp only [pairing, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

variable (add : ∀ X Y Z : ModuleCat.{0} H, Module.Finite H Y →
  ∀ (f : X →ₗ[H] Y) (g : Y →ₗ[H] Z), Function.Injective f → Function.Surjective g →
    Function.Exact f g → dimv Y = dimv X + dimv Z)

include add in
theorem vanishes (P : ModuleCat.{0} H) (fp : Module.Finite H P) (hp : Subsingleton P) :
    dimv P = 0 := by
  have e : Function.Exact (LinearMap.id : P →ₗ[H] P) (LinearMap.id : P →ₗ[H] P) := by
    intro x
    exact ⟨fun _ => ⟨x,rfl⟩, fun _ => hp.elim _ _⟩
  have h := add P P P fp LinearMap.id LinearMap.id Function.injective_id Function.surjective_id e
  exact add_left_cancel (show dimv P + dimv P = dimv P + 0 by rw [← h,add_zero])

variable {S T : B → ModuleCat.{0} H}
variable (her : IsHeredRing H)
variable (allS : ∀ Z : ModuleCat.{0} H, IsSimpleModule H Z → ∃ i, Nonempty (Z ≅ S i))
variable (q : ∀ i, T i →ₗ[H] S i)
variable (cov : ∀ i, Nontrivial (T i) ∧ Module.Finite H (T i) ∧ Module.Projective H (T i) ∧
  Function.Surjective (q i) ∧ ∀ a : T i →ₗ[H] T i, (q i).comp a = q i → a = LinearMap.id)
variable (test : ∀ i, ∀ X : ModuleCat.{0} H, Module.Finite H X →
  (Module.finrank k (T i ⟶ X) : ℤ) = pairing ev (dimv (T i)) (dimv X))

include add her allS cov test in
theorem on_projectives (X : ModuleCat.{0} H) (fx : Module.Finite H X) :
    ∀ P : ModuleCat.{0} H, Module.Finite H P → Module.Projective H P →
      (Module.finrank k (P ⟶ X) : ℤ) = pairing ev (dimv P) (dimv X) := by
  apply P6SEPARATE.finite_ind k (fun P => Module.Projective H P →
    (Module.finrank k (P ⟶ X) : ℤ) = pairing ev (dimv P) (dimv X))
  intro P fp ih pp
  rcases subsingleton_or_nontrivial P with h0 | hn
  · letI : Subsingleton (P ⟶ X) := ⟨by
      intro f g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rw [show x = 0 from h0.elim _ _,map_zero,map_zero]⟩
    rw [Module.finrank_zero_of_subsingleton, vanishes dimv add P fp h0]
    simp [pairing]
  obtain ⟨i,f,hf⟩ := simple_quotient allS fp hn
  obtain ⟨ntt,ft,pt,hq,top⟩ := cov i
  obtain ⟨p,s,hs⟩ := retract pp pt (q i) hq top f hf
  have sur : Function.Surjective p := fun x => ⟨s x, DFunLike.congr_fun hs x⟩
  have nt : LinearMap.ker p ≠ ⊤ := by
    intro e
    letI := ntt
    obtain ⟨y,hy⟩ := exists_ne (0 : T i)
    obtain ⟨x,hx⟩ := sur y
    apply hy
    rw [← hx, ← LinearMap.mem_ker, e]
    trivial
  have v := add (ModuleCat.of H (LinearMap.ker p)) P (T i) fp (LinearMap.ker p).subtype p (LinearMap.ker p).subtype_injective sur
    (LinearMap.exact_subtype_ker_map p)
  rw [hom_split k fp ft fx p s hs,Nat.cast_add, ih _ nt (her _ _),test i X fx,v,add_pair]

include add her allS cov test in
theorem resolution (N X P0 P1 : ModuleCat.{0} H) (_ : Module.Finite H N) (fx : Module.Finite H X)
    (fp0 : Module.Finite H P0) (fp1 : Module.Finite H P1)
    (pp0 : Module.Projective H P0) (pp1 : Module.Projective H P1)
    (f : P1 →ₗ[H] P0) (g : P0 →ₗ[H] N) (hi : Function.Injective f)
    (hs : Function.Surjective g) (he : Function.Exact f g) :
    (Module.finrank k (P0 ⟶ X) : ℤ) - (Module.finrank k (P1 ⟶ X) : ℤ)
      = ∑ i, ∑ j, (dimv N i : ℤ) * (dimv X j : ℤ) * ev i j := by
  have h := on_projectives k dimv ev add her allS q cov test X fx
  rw [h P0 fp0 pp0, h P1 fp1 pp1, add _ _ _ fp0 f g hi hs he, add_pair,add_sub_cancel_left]
  rfl

end P6PROJECTIVE

noncomputable section
namespace P6Species.Spec
open CategoryTheory
open scoped ModuleCat.Algebra
variable {B E : Type} [DecidableEq B] (S : Spec B E)

theorem corner_idem (v : B) : S.corner v 1 * S.corner v 1 = S.corner v 1 := by
  rw [← S.corner_mul, one_mul]

def Psub (v : B) : Submodule S.H S.H where
  carrier := {h | h * S.corner v 1 = h}
  zero_mem' := zero_mul _
  add_mem' := by
    intro h g hh hg
    change h * S.corner v 1 = h at hh
    change g * S.corner v 1 = g at hg
    exact (add_mul h g _).trans (congrArg₂ (· + ·) hh hg)
  smul_mem' := by
    intro r h hh
    change h * S.corner v 1 = h at hh
    change r * h * S.corner v 1 = r * h
    rw [mul_assoc, hh]

def P (v : B) := ModuleCat.of S.H (S.Psub v)
def Pval (v : B) : S.P v →ₗ[S.H] S.H := (S.Psub v).subtype

theorem Pval_injective (v : B) : Function.Injective (S.Pval v) := (S.Psub v).subtype_injective

theorem Pfix (v : B) (p : S.P v) : S.Pval v p * S.corner v 1 = S.Pval v p :=
  (show S.Psub v from p).property

def Pproj (v : B) : S.H →ₗ[S.H] S.P v :=
  show S.H →ₗ[S.H] S.Psub v from
    { toFun := fun h => ⟨h * S.corner v 1, by
        change h * S.corner v 1 * S.corner v 1 = h * S.corner v 1
        rw [mul_assoc, S.corner_idem]⟩
      map_add' := fun h g => Subtype.ext (add_mul h g _)
      map_smul' := fun h g => Subtype.ext (mul_assoc h g _) }

theorem P_projective (v : B) : Module.Projective S.H (S.P v) := by
  refine Module.Projective.of_split (S.Pval v) (S.Pproj v) ?_
  exact LinearMap.ext fun p => S.Pval_injective v (S.Pfix v p)

theorem P_finite [Finite B] [Finite E] (v : B) : Module.Finite S.H (S.P v) := by
  haveI : Finite S.H := by change Finite (S.D × S.A); infer_instance
  haveI : Finite (S.P v) := Finite.of_injective _ (S.Pval_injective v)
  infer_instance

def gen (v : B) : S.P v :=
  show S.Psub v from ⟨S.corner v 1, S.corner_idem v⟩

theorem gen_val (v : B) : S.Pval v (S.gen v) = S.corner v 1 := rfl

theorem P_gen (v : B) (p : S.P v) : S.Pval v p • S.gen v = p :=
  S.Pval_injective v (S.Pfix v p)

theorem gen_fixed (v : B) : S.corner v 1 • S.gen v = S.gen v :=
  S.P_gen v (S.gen v)

def q (v : B) : S.P v →ₗ[S.H] S.simple v where
  toFun p := S.write v (S.vertex v (S.Pval v p))
  map_add' := by
    intro x y
    rw [map_add, map_add]
    rfl
  map_smul' := by
    intro h x
    change S.write v (S.vertex v (S.Pval v (h • x))) = h • S.write v (S.vertex v (S.Pval v x))
    rw [map_smul, smul_eq_mul, map_mul]
    rfl

theorem q_gen (v : B) : S.q v (S.gen v) = S.write v 1 := by
  change S.write v ((Pi.single v 1 : S.D) v) = _
  rw [Pi.single_eq_same]

theorem q_surjective (v : B) : Function.Surjective (S.q v) := by
  intro x
  obtain ⟨h, hh⟩ := S.vertex_surj v (S.read v x)
  refine ⟨h • S.gen v, ?_⟩
  rw [map_smul, S.q_gen]
  change S.vertex v h * 1 = S.read v x
  rw [hh, mul_one]

theorem corner_sandwich (col : B → Bool)
    (hc : ∀ a, col (S.src a) = false ∧ col (S.tgt a) = true)
    (v : B) (y : S.H) :
    S.corner v 1 * y * S.corner v 1 = S.corner v (y.fst v) := by
  apply TrivSqZeroExt.ext
  · change (Pi.single v 1 : S.D) * y.fst * Pi.single v 1 = Pi.single v (y.fst v)
    rw [← Pi.single_mul_left, one_mul, ← Pi.single_mul, mul_one]
  · funext a
    rw [S.arrow_product, S.arrow_product]
    have he : S.src a ≠ v ∨ S.tgt a ≠ v := by
      by_cases h : S.src a = v
      · right
        intro eq
        have h' := hc a
        rw [h, eq] at h'
        simp_all
      · exact Or.inl h
    rcases he with h | h <;> simp [corner, Pi.single_eq_of_ne h]

theorem q_rigid (col : B → Bool)
    (hc : ∀ a, col (S.src a) = false ∧ col (S.tgt a) = true)
    (v : B) (a : S.P v →ₗ[S.H] S.P v) (ha : (S.q v).comp a = S.q v) :
    a = LinearMap.id := by
  have hv : (S.Pval v (a (S.gen v))).fst v = 1 := by
    have h : S.q v (a (S.gen v)) = S.q v (S.gen v) := LinearMap.congr_fun ha (S.gen v)
    rw [S.q_gen] at h
    exact congrArg (S.read v) h
  have he : S.corner v 1 * S.Pval v (a (S.gen v)) = S.Pval v (a (S.gen v)) := by
    change S.Pval v (S.corner v 1 • a (S.gen v)) = _
    rw [← map_smul, S.gen_fixed]
  have hgen : a (S.gen v) = S.gen v := by
    apply S.Pval_injective
    have h := S.corner_sandwich col hc v (S.Pval v (a (S.gen v)))
    rw [he, S.Pfix, hv] at h
    exact h
  apply LinearMap.ext
  intro p
  change a p = p
  calc
    a p = a (S.Pval v p • S.gen v) := congrArg a (S.P_gen v p).symm
    _ = p := by rw [map_smul, hgen, S.P_gen]

instance nodeBase (X : ModuleCat.{0} S.H) (v : B) : Module k (S.node X v) :=
  Module.compHom _ (algebraMap k (K (S.d v)))

-- Use the scalar action of this vector space for the tower as well.
instance (priority := high) nodeBaseSmul (X : ModuleCat.{0} S.H) (v : B) :
    SMul k (S.node X v) := (S.nodeBase X v).toSMul

instance nodeTower (X : ModuleCat.{0} S.H) (v : B) :
    IsScalarTower k (K (S.d v)) (S.node X v) :=
  IsScalarTower.of_compHom k (K (S.d v)) (S.node X v)

theorem corner_base (v : B) (c : k) :
    S.corner v (algebraMap k (K (S.d v)) c) = algebraMap k S.H c * S.corner v 1 := by
  change TrivSqZeroExt.inl (Pi.single v (algebraMap k (K (S.d v)) c) : S.D) =
    (TrivSqZeroExt.inl (algebraMap k S.D c) * TrivSqZeroExt.inl (Pi.single v 1 : S.D) : S.H)
  rw [TrivSqZeroExt.inl_mul_inl, ← Pi.single_mul_right, mul_one]
  rfl

def fromNode (v : B) (X : ModuleCat.{0} S.H) (x : S.node X v) : S.P v ⟶ X :=
  ModuleCat.ofHom (X := S.P v) (Y := X)
    ({ toFun := fun p => S.Pval v p • (x : X)
       map_add' := by intro p r; rw [map_add, add_smul]
       map_smul' := by
         intro h p
         change S.Pval v (h • p) • (x : X) = h • (S.Pval v p • (x : X))
         rw [map_smul, smul_eq_mul, mul_smul] } : S.P v →ₗ[S.H] X)

def P_hom (v : B) (X : ModuleCat.{0} S.H) : (S.P v ⟶ X) ≃ₗ[k] S.node X v where
  toFun f := ⟨f.hom (S.gen v), by
    change S.corner v 1 • f.hom (S.gen v) = f.hom (S.gen v)
    rw [← map_smul, S.gen_fixed]⟩
  invFun := S.fromNode v X
  map_add' _ _ := rfl
  map_smul' c f := by
    apply Subtype.ext
    change algebraMap k S.H c • f.hom (S.gen v) =
      S.corner v (algebraMap k (K (S.d v)) c) • f.hom (S.gen v)
    rw [S.corner_base, mul_smul, ← map_smul f.hom (S.corner v 1), S.gen_fixed]
  right_inv x := Subtype.ext (S.fixed x)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change S.Pval v p • f.hom (S.gen v) = f.hom p
    rw [← map_smul, S.P_gen]

theorem P_rank (v : B) (X : ModuleCat.{0} S.H) :
    Module.finrank k (S.P v ⟶ X) = Module.finrank k (K (S.d v)) * S.dimv X v := by
  rw [(S.P_hom v X).finrank_eq]
  exact (Module.finrank_mul_finrank k (K (S.d v)) (S.node X v)).symm

end P6Species.Spec
end

/-!
## Corners of vertex projectives

1. inside embeds the j-node of H eᵢ into H. Its image is fixed by both
   projections by sandwich. Conversely extract realizes every sandwich.
2. fst_zero and snd_zero apply the explicit multiplication law to show
   all but the diagonal coordinate or the specified arrow vanish.
3. diagonal uses Spec.corner_sandwich. Evaluation is an isomorphism
   with the single vertex field. In edge_rank the unique surviving
   arrow coordinate is likewise an isomorphism. Every other corner
   is zero by no_edge. The ranks here are over the common base field.
-/
noncomputable section
namespace P6Species.Spec
variable {B E : Type} [DecidableEq B] (S : Spec B E)
variable {i j : B}

def inside (i j : B) : S.node (S.P i) j →ₗ[k] S.H where
  toFun x := S.Pval i x.val
  map_add' _ _ := rfl
  map_smul' c x := by
    change S.Pval i (S.corner j (algebraMap k (K (S.d j)) c) • x.val) = c • S.Pval i x.val
    rw [S.corner_base,mul_smul,S.fixed,map_smul]
    exact (Algebra.smul_def c (S.Pval i x.val)).symm

theorem inside_inj (i j : B) : Function.Injective (S.inside i j) :=
  fun _ _ h => Subtype.ext (S.Pval_injective i h)

theorem sandwich (x : S.node (S.P i) j) :
    S.corner j 1 * S.inside i j x * S.corner i 1 = S.inside i j x := by
  have left : S.corner j 1 * S.inside i j x = S.inside i j x := by
    change S.Pval i (S.corner j 1 • x.val) = S.Pval i x.val
    rw [S.fixed]
  rw [left]
  exact S.Pfix i x.val

def extract (i j : B) (y : S.H) := S.project (S.P i) j (S.Pproj i y)

theorem extract_val (i j : B) (y : S.H) :
    S.inside i j (S.extract i j y) = S.corner j 1 * y * S.corner i 1 :=
  (mul_assoc _ _ _).symm

theorem fst_zero (h : i ≠ j) (x : S.node (S.P i) j) : (S.inside i j x).fst = 0 := by
  rw [← S.sandwich x]
  funext b
  change (Pi.single j 1 : S.D) b * (S.inside i j x).fst b * (Pi.single i 1 : S.D) b = 0
  by_cases e : b = i
  · rw [e,Pi.single_eq_of_ne h,zero_mul,zero_mul]
  · rw [Pi.single_eq_of_ne e,mul_zero]

theorem snd_zero (x : S.node (S.P i) j) (a : E)
    (h : ¬ (S.src a = i ∧ S.tgt a = j)) : (S.inside i j x).snd a = 0 := by
  rw [← S.sandwich x, S.arrow_product, S.arrow_product]
  by_cases e : S.src a = i
  · have u : S.tgt a ≠ j := fun h' => h ⟨e,h'⟩
    simp [corner, Pi.single_eq_of_ne u]
  · simp [corner, Pi.single_eq_of_ne e]

theorem no_edge (h : i ≠ j) (hne : ∀ a, ¬ (S.src a = i ∧ S.tgt a = j)) :
    Module.finrank k (S.node (S.P i) j) = 0 := by
  have hz (x : S.node (S.P i) j) : S.inside i j x = 0 :=
    TrivSqZeroExt.ext (S.fst_zero h x) (funext (fun a => S.snd_zero x a (hne a)))
  letI : Subsingleton (S.node (S.P i) j) :=
    ⟨fun x y => S.inside_inj i j ((hz x).trans (hz y).symm)⟩
  exact Module.finrank_zero_of_subsingleton

theorem diagonal (col : B → Bool) (hc : ∀ a, col (S.src a) = false ∧ col (S.tgt a) = true)
    (i : B) : Module.finrank k (S.node (S.P i) i) = Module.finrank k (K (S.d i)) := by
  let f : S.node (S.P i) i →ₗ[k] K (S.d i) := (S.vertex i).toLinearMap.comp (S.inside i i)
  have inv (x : S.node (S.P i) i) : S.corner i (f x) = S.inside i i x :=
    (S.corner_sandwich col hc i (S.inside i i x)).symm.trans (S.sandwich x)
  have hinj : Function.Injective f := by
    intro x y h
    apply S.inside_inj
    rw [← inv x,← inv y,h]
  have hsur : Function.Surjective f := by
    intro c
    refine ⟨S.extract i i (S.corner i c), ?_⟩
    change (S.inside i i (S.extract i i (S.corner i c))).fst i = c
    rw [S.extract_val, S.corner_sandwich col hc]
    simp [corner]
  exact (LinearEquiv.ofBijective f ⟨hinj,hsur⟩).finrank_eq

theorem edge_rank (h : i ≠ j) (a : E) (ha : S.src a = i ∧ S.tgt a = j)
    (uniq : ∀ b, S.src b = i ∧ S.tgt b = j → b = a) :
    Module.finrank k (S.node (S.P i) j) = Module.finrank k (K (S.m a)) := by
  classical
  let f : S.node (S.P i) j →ₗ[k] K (S.m a) :=
    { toFun := fun x => (S.inside i j x).snd a
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro c x; rw [map_smul]; rfl }
  have hinj : Function.Injective f := by
    intro x y e
    apply S.inside_inj
    apply TrivSqZeroExt.ext
    · rw [S.fst_zero h x,S.fst_zero h y]
    · funext b
      by_cases hb : S.src b = i ∧ S.tgt b = j
      · rw [uniq b hb]
        exact e
      · rw [S.snd_zero x b hb,S.snd_zero y b hb]
  have hsur : Function.Surjective f := by
    intro c
    let y : S.H := TrivSqZeroExt.inr (Pi.single a c : S.A)
    refine ⟨S.extract i j y,?_⟩
    change (S.inside i j (S.extract i j y)).snd a = c
    rw [S.extract_val, S.arrow_product, S.arrow_product]
    obtain ⟨rfl,rfl⟩ := ha
    simp [corner, y]
  exact (LinearEquiv.ofBijective f ⟨hinj,hsur⟩).finrank_eq

end P6Species.Spec
end

/-!
## The projective row of the oriented Euler matrix

The diagonal of the i-th projective is one. At each other vertex
its dimension times the vertex degree is the degree of the incoming
arrow from i, or zero if that arrow is absent. These equalities are
expressed by h. When this dimension is nonzero away from i, its
vertex is a sink. Its Euler row is therefore supported on the diagonal.
Thus for each target j, row i contributes E(i,j) and the one possible
extra term cancels it exactly when j differs from i. Interchange the
two sums to recover dᵢ times the i-th coordinate of an arbitrary target.
-/
namespace P6PROJECTIVE
open F16
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem cancel_vertex (χ : Bicolouring cs) (d : B → ℕ) (hd : ∀ j, 0 < d j) (i : B)
    (p : B → ℕ) (h : ∀ j, (p j : ℤ) * (d j : ℤ) =
      if i = j then (d j : ℤ) else - P6SCALE.euler χ d i j) (m : B → ℕ) :
    pairing (P6SCALE.euler χ d) p m = (d i : ℤ) * (m i : ℤ) := by
  have nz (v : B) : (d v : ℤ) ≠ 0 := by exact_mod_cast (hd v).ne'
  have hei : (p i : ℤ) = 1 := by
    apply mul_right_cancel₀ (nz i)
    rw [h,if_pos rfl,one_mul]
  have black {v : B} (ne : i ≠ v) (hp : (p v : ℤ) ≠ 0) : χ.colour v = true := by
    have nonzero : P6SCALE.euler χ d i v ≠ 0 := by
      intro hz
      have hv := h v
      rw [if_neg ne,hz,neg_zero] at hv
      exact mul_ne_zero hp (nz v) hv
    have adj : M i v ≠ 2 := by
      intro e
      exact nonzero (by simp [P6SCALE.euler,ne,e])
    have white : χ.colour i = false := by
      cases hc : χ.colour i
      · rfl
      · exact (nonzero (by simp [P6SCALE.euler,ne,hc])).elim
    have hh := Glue.colour_ne_of_adj χ (F36.Glue.coxeterGraph_adj_iff.mpr ⟨ne,adj⟩)
    rw [white] at hh
    exact Bool.eq_true_of_not_eq_false (Ne.symm hh)
  have entry (v j : B) : (p v : ℤ) * P6SCALE.euler χ d v j =
      (if v = i then P6SCALE.euler χ d i j else 0) +
      (if v = j then (if i = j then 0 else -P6SCALE.euler χ d i j) else 0) := by
    by_cases vi : v = i
    · subst v
      rw [hei,one_mul,if_pos rfl]
      by_cases ej : i = j <;> simp [ej]
    by_cases vj : v = j
    · subst v
      rw [if_neg vi,zero_add,if_pos rfl,if_neg (Ne.symm vi)]
      simpa only [P6SCALE.euler,ite_true,if_neg (Ne.symm vi)] using h j
    rw [if_neg vi,if_neg vj,add_zero]
    by_cases hp : (p v : ℤ) = 0
    · rw [hp,zero_mul]
    · simp [P6SCALE.euler,vj,black (Ne.symm vi) hp]
  have col (j : B) :
      (∑ v, (p v : ℤ) * (m j : ℤ) * P6SCALE.euler χ d v j) =
      if i = j then (d i : ℤ) * m i else 0 := by
    calc
      _ = (∑ v, (p v : ℤ) * P6SCALE.euler χ d v j) * m j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun v _ => mul_right_comm _ _ _)
      _ = _ := by
        simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq', Finset.mem_univ, if_true]
        by_cases e : i = j
        · subst j
          simp [P6SCALE.euler]
        · simp [e]
  rw [pairing,Finset.sum_comm]
  simp only [col, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end P6PROJECTIVE

namespace P6PROJECTIVE
open F16 P6HLAY P6Species CategoryTheory
open scoped ModuleCat.Algebra
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (χ : Bicolouring cs) (S : Spec B (Arrow χ))

def Arrows : Prop :=
  ∀ a, S.src a = a.val.1 ∧ S.tgt a = a.val.2 ∧
    χ.colour (S.src a) = false ∧ χ.colour (S.tgt a) = true ∧
    Module.finrank k (K (S.m a)) = max (S.d (S.src a)) (S.d (S.tgt a))

theorem vertex_weights (deg : ∀ v, Module.finrank k (K (S.d v)) = S.d v)
    (ha : Arrows χ S) (i j : B) :
    (S.dimv (S.P i) j : ℤ) * (S.d j : ℤ) =
      if i = j then (S.d j : ℤ) else -P6SCALE.euler χ S.d i j := by
  have h : S.dimv (S.P i) j * S.d j = Module.finrank k (S.node (S.P i) j) := by
    rw [Nat.mul_comm,← deg j]
    exact Module.finrank_mul_finrank k (K (S.d j)) (S.node (S.P i) j)
  rw [← Nat.cast_mul,h]
  by_cases ij : i = j
  · subst j
    rw [S.diagonal χ.colour (fun a => ⟨(ha a).2.2.1,(ha a).2.2.2.1⟩),deg,if_pos rfl]
  rw [if_neg ij]
  by_cases link : M i j ≠ 2 ∧ χ.colour i = false
  · let a : Arrow χ := ⟨(i,j), F36.Glue.coxeterGraph_adj_iff.mpr ⟨ij,link.1⟩,link.2⟩
    have src : S.src a = i := (ha a).1
    have tgt : S.tgt a = j := (ha a).2.1
    have uq (b : Arrow χ) (hb : S.src b = i ∧ S.tgt b = j) : b = a := by
      apply Subtype.ext
      exact Prod.ext ((ha b).1.symm.trans hb.1) ((ha b).2.1.symm.trans hb.2)
    rw [S.edge_rank ij a ⟨src,tgt⟩ uq, (ha a).2.2.2.2,src,tgt]
    simp [P6SCALE.euler,ij,link.1,link.2]
  have none (a : Arrow χ) : ¬ (S.src a = i ∧ S.tgt a = j) := by
    rintro ⟨hi,hj⟩
    have hi' := (ha a).1.symm.trans hi
    have hj' := (ha a).2.1.symm.trans hj
    exact link (by rw [← hi',← hj']; exact ⟨(F36.Glue.coxeterGraph_adj_iff.mp a.property.1).2,a.property.2⟩)
  rw [S.no_edge ij none]
  by_cases e : M i j = 2
  · simp [P6SCALE.euler,ij,e]
  · have c : χ.colour i = true := Bool.eq_true_of_not_eq_false (fun u => link ⟨e,u⟩)
    simp [P6SCALE.euler,ij,c]

theorem algebra_resolution (her : IsHeredRing S.H) (hd : ∀ v, 0 < S.d v)
    (deg : ∀ v, Module.finrank k (K (S.d v)) = S.d v) (ha : Arrows χ S) :
    P6FAMILY.Resolution χ S := by
  apply resolution k S.dimv (P6SCALE.euler χ S.d) S.add her S.all_simple S.q
  · intro i
    haveI : Nontrivial (S.simple i) := ⟨S.write i 0, S.write i 1, fun h => zero_ne_one (show (0 : K (S.d i)) = 1 from congrArg (S.read i) h)⟩
    have nt : Nontrivial (S.P i) := (S.q_surjective i).nontrivial
    exact ⟨nt, S.P_finite i, S.P_projective i, S.q_surjective i,
      S.q_rigid χ.colour (fun a => ⟨(ha a).2.2.1,(ha a).2.2.2.1⟩) i⟩
  · intro i X _
    rw [S.P_rank i X,deg,Nat.cast_mul]
    exact (cancel_vertex χ S.d hd i _ (vertex_weights χ S deg ha i) (S.dimv X)).symm
end P6PROJECTIVE

namespace P6RAY
open F16 Classical P6P34.Alternating
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem primitive_le {t : B → ℝ} {x : B →₀ ℝ} {u v : ℝ} {n m : B → ℕ}
    (p : Primitive t x u n) (q : Primitive t x v m) : u ≤ v := by
  obtain ⟨k, hk, h, _⟩ := p.2.2 v q.1 m q.2.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  rw [h]
  exact le_mul_of_one_le_left p.1.le hk1

theorem unique_vector (cs : CoxeterSystem M W) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hint : Integral M t) (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) :
    ∃! z : ℝ × (B → ℕ), Primitive t x z.1 z.2 := by
  obtain ⟨⟨g, j, hj⟩, hpos⟩ := hx
  obtain ⟨n, hn⟩ := vector_on_ray cs ht hint g j hj hpos
  have p := ray_multiple cs ht hint g j hj hn
  refine ⟨⟨t j, n⟩, p, ?_⟩
  rintro ⟨v,m⟩ q
  change Primitive t x v m at q
  have h : v = t j := le_antisymm (primitive_le q p) (primitive_le p q)
  apply Prod.ext h
  change m = n
  funext i
  have eq : (m i : ℝ) = (n i : ℝ) := by
    apply mul_right_cancel₀ (ht i).ne'
    rw [q.2.1 i, hn i, h]
  exact_mod_cast eq

theorem simple_point (cs : CoxeterSystem M W) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hint : Integral M t) (i : B) :
    Primitive t (simpleRoot i) (t i) (Pi.single i 1) := by
  apply ray_multiple cs ht hint (1 : W) i (Glue.geometricRepresentation_one_apply cs _)
  intro j
  by_cases e : i = j
  · subst j
    simp [simpleRoot]
  · simp [simpleRoot, e, Ne.symm e]

open P6Species CategoryTheory
open scoped ModuleCat.Algebra

theorem unitProof_P6Weighted (χ : Bicolouring cs) (hc : P6V.IsCryst M) :
    ∃ (S : Spec B (Arrow χ)) (t : B → ℝ),
      Module.Finite k S.H ∧ P6HLAY.IsHeredRing S.H ∧
      (∀ i, Module.Finite S.H (S.simple i) ∧ IsSimpleModule S.H (S.simple i)) ∧
      (∀ X : ModuleCat.{0} S.H, IsSimpleModule S.H X → ∃ i, Nonempty (X ≅ S.simple i)) ∧
      (∀ i, t i ^ 2 = (Module.finrank k (S.simple i ⟶ S.simple i) : ℝ)) ∧
      (∀ i, 0 < t i) ∧ (∀ i, t i ^ 2 = (S.d i : ℝ)) ∧
      (∀ i, Module.finrank k (K (S.d i)) = S.d i) ∧
      (∀ e, S.src e = e.val.1 ∧ S.tgt e = e.val.2 ∧
        χ.colour (S.src e) = false ∧ χ.colour (S.tgt e) = true ∧
        Module.finrank k (K (S.m e)) = max (S.d (S.src e)) (S.d (S.tgt e))) ∧
      (∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
        2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) ∧
      (∀ x ∈ positiveRoots cs, ∃! z : ℝ × (B → ℕ), Primitive t x z.1 z.2) ∧
      (∀ i, Primitive t (simpleRoot i) (t i) (Pi.single i 1)) ∧
      ∀ (x y : B →₀ ℝ) (u v : ℝ) (n m : B → ℕ), OnRay t x u n → OnRay t y v m →
        ((∑ i, ∑ j, (n i : ℤ) * (m j : ℤ) * P6SCALE.euler χ S.d i j : ℤ) : ℝ) =
          u * v * eul χ x y := by
  obtain ⟨d, t, ht, hs, ha, he⟩ := P6SCALE.unitProof_P6SCALE χ hc
  have hint := cartan_integral χ ht hs ha he
  have pos : ∀ i, 0 < d i := by
    intro i
    have hh : 0 < (d i : ℝ) := by rw [← hs]; exact sq_pos_of_pos (ht i)
    exact_mod_cast hh
  have col (a : Arrow χ) : χ.colour a.val.2 = true := by
    have h := F16.Glue.colour_ne_of_adj χ a.property.1
    rw [a.property.2] at h
    exact Bool.eq_true_of_not_eq_false (Ne.symm h)
  let S := mkSpecies χ d pos ha
  refine ⟨S, t, inferInstance, ?_, fun i => ⟨S.finite_simple i, S.isSimple i⟩,
    S.all_simple, ?_, ht, hs, ?_, ?_, he,
    unique_vector cs ht hint, simple_point cs ht hint, ?_⟩
  · exact Spec.hered _ χ.colour (fun a => ⟨a.property.2, col a⟩)
  · intro i
    rw [S.simple_degree]
    change t i ^ 2 = (Module.finrank k (K (d i)) : ℝ)
    rw [GaloisField.finrank 2 (pos i).ne', hs]
  · exact fun i => GaloisField.finrank 2 (pos i).ne'
  · intro e
    exact ⟨rfl, rfl, e.property.2, col e,
      GaloisField.finrank 2 (lt_of_lt_of_le (pos _) (le_max_left _ _)).ne'⟩
  · exact fun _ _ _ _ _ _ hn hm => oriented χ hs he hn hm

end P6RAY

namespace P6BUILD
open F1 F16 P6V P6HLAY P6P34.Alternating P6Species P6PROJECTIVE P6RAY P6FAMILY

theorem prepared {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hc : IsCryst M) :
    ∃ (S : Spec B (Arrow χ)) (t : B → ℝ),
      IsHeredRing S.H ∧ (∀ i, 0 < t i) ∧ (∀ i, t i ^ 2 = (S.d i : ℝ)) ∧
      Arrows χ S ∧
      (∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
        2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) ∧
      (∀ x ∈ positiveRoots cs, ∃! z : ℝ × (B → ℕ), Primitive t x z.1 z.2) ∧
      Resolution χ S := by
  obtain ⟨S,t,_,her,_,_,_,ht,hs,deg,ha,he,prim,_,_⟩ := unitProof_P6Weighted χ hc
  have hd : ∀ v, 0 < S.d v := by
    intro v
    have hp : 0 < (S.d v : ℝ) := by rw [← hs]; exact sq_pos_of_pos (ht v)
    exact_mod_cast hp
  exact ⟨S,t,her,ht,hs,ha,he,prim,algebra_resolution χ S her hd deg ha⟩

/-- An explicit universal target for the remaining module construction. -/
def FamilyInput : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M →
    2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (S : Spec B (Arrow χ)) (t : B → ℝ),
      IsHeredRing S.H → (∀ i, 0 < t i) → (∀ i, t i ^ 2 = (S.d i : ℝ)) →
      Arrows χ S →
      (∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
        2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) →
      (∀ x ∈ positiveRoots cs, ∃! z : ℝ × (B → ℕ), Primitive t x z.1 z.2) →
      Resolution χ S → Nonempty (Family (cs := cs) S t)

theorem higher_of_family (make : FamilyInput) : BuildHigher := by
  intro B W _ _ M _ _ cs hi hc hn χ
  obtain ⟨S,t,her,ht,hs,ha,he,prim,euler⟩ := prepared χ hc
  obtain ⟨F⟩ := make B W M cs hi hc hn χ S t her ht hs ha he prim euler
  exact ⟨data χ S t hi her ht hs he F euler⟩

theorem dictionary_of_family (make : FamilyInput) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
      [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M →
      ∀ χ : Bicolouring cs, ∃ h : HerdModel χ, P6P34.PROP34 h :=
  exists_dictionary_of_higher (higher_of_family make)

end P6BUILD

namespace P6HERDALL

open F1 F16 P6V P6HLAY P6P34.Alternating P6Species P6PROJECTIVE P6RAY P6FAMILY

/-- a model of the hereditary layer for every finite
irreducible crystallographic Coxeter system and every bicolouring. -/
def REDUCED : Prop := P6BUILD.FamilyInput → P6HLAY.HERD

/-- The weaker input: -/
def FamilyOne : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
      ∃ (S : Spec B (Arrow χ)) (t : B → ℝ), IsHeredRing S.H ∧ (∀ i, 0 < t i) ∧ (∀ i, t i ^ 2 = (S.d i : ℝ)) ∧
        (∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
          2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) ∧
        Resolution χ S ∧ Nonempty (Family (cs := cs) S t)

def REDUCED1 : Prop := FamilyOne → P6HLAY.HERD

/-- The weaker input follows from the named input (the prepared species exists). -/
def WEAKER : Prop := P6BUILD.FamilyInput → FamilyOne

/-- Unconditional: every rank-one system (one node) carries a model, for every bicolouring. -/
def RANKONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → Fintype.card B = 1 → ∀ χ : Bicolouring cs, Nonempty (HerdModel χ)

/-- Unconditional: positive-root algebra data on a system give a model (the bridge, for every type and colouring). -/
def ROOTDATA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    [Nonempty B] (χ : Bicolouring cs), P6P34.Alternating.RootData χ → Nonempty (HerdModel χ)

/-- Unconditional, one system at a time: a species on the white-to-black arrows of the colouring with a hereditary algebra,
positive scales, the symmetrised Euler form, the resolution identity and a positive-root family gives a model. -/
def FAMILYDATA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (S : Spec B (Arrow χ)) (t : B → ℝ),
      IsHeredRing S.H → (∀ i, 0 < t i) → (∀ i, t i ^ 2 = (S.d i : ℝ)) →
      (∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
        2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) →
      Resolution χ S → Family (cs := cs) S t → Nonempty (HerdModel χ)

/-- the existence of the model reduced to the family input (in two strengths), the rank-one case, the bridge
from root data and the bridge from one species with a family. -/
def UNIT_P6HERDALL : Prop := REDUCED ∧ REDUCED1 ∧ WEAKER ∧ RANKONE ∧ ROOTDATA ∧ FAMILYDATA

end P6HERDALL

theorem P6HERDALL.unitProof_P6HERDALL : P6HERDALL.UNIT_P6HERDALL := by
  have rank1 : P6HERDALL.RANKONE := by
    intro B W _ _ M _ _ cs hi _ h1 χ
    letI : Nonempty B := hi.1
    obtain ⟨i, hu⟩ := Fintype.card_eq_one_iff.mp h1
    exact ⟨(P6P34.Alternating.RankOne.data χ i hu).model⟩
  have fam : P6HERDALL.FAMILYDATA := by
    intro B W _ _ M _ _ cs hi χ S t her ht hs he euler F
    letI : Nonempty B := hi.1
    exact ⟨(P6FAMILY.data χ S t hi her ht hs he F euler).model⟩
  have red1 : P6HERDALL.REDUCED1 := by
    intro make B W _ _ M _ _ cs hi hc χ
    by_cases h : Fintype.card B = 1
    · exact rank1 B W M cs hi hc h χ
    · letI : Nonempty B := hi.1
      have hn : 0 < Fintype.card B := Fintype.card_pos
      obtain ⟨S, t, her, ht, hs, he, euler, ⟨F⟩⟩ := make B W M cs hi hc (by omega) χ
      exact fam B W M cs hi χ S t her ht hs he euler F
  have weaker : P6HERDALL.WEAKER := by
    intro make B W _ _ M _ _ cs hi hc hn χ
    obtain ⟨S, t, her, ht, hs, ha, he, prim, euler⟩ := P6BUILD.prepared χ hc
    exact ⟨S, t, her, ht, hs, he, euler, make B W M cs hi hc hn χ S t her ht hs ha he prim euler⟩
  refine ⟨fun make => red1 (weaker make), red1, weaker, rank1, ?_, fam⟩
  intro B W _ _ M _ _ cs _ χ d
  exact ⟨d.model⟩

namespace FAMINB
open P6Species FAMIN

variable {B E : Type} (S : Spec B E)

/-- (a) The action of a module over the species algebra: `d c x = inl c • x`, `a z x = inr z • x`. -/
noncomputable def actOf (X : Type) [AddCommGroup X] [Module S.H X] : Act S.leftMap.toRingHom S.rightMap.toRingHom X where
  d c x := (TrivSqZeroExt.inl c : S.H) • x
  a z x := (TrivSqZeroExt.inr z : S.H) • x
  d_add c x y := smul_add _ x y
  d_addl c c' x := by rw [TrivSqZeroExt.inl_add, add_smul]
  d_one x := by rw [TrivSqZeroExt.inl_one, one_smul]
  d_mul c c' x := by rw [← mul_smul, TrivSqZeroExt.inl_mul_inl]
  a_add z x y := smul_add _ x y
  a_addl z z' x := by rw [TrivSqZeroExt.inr_add, add_smul]
  tgt c z x := by
    rw [← mul_smul, TrivSqZeroExt.inl_mul_inr]
    rfl
  src c z x := by
    rw [← mul_smul, TrivSqZeroExt.inr_mul_inl]
    rfl
  sq z z' x := by rw [← mul_smul, TrivSqZeroExt.inr_mul_inr, zero_smul]

/-- (b) Conversely an action is a module: `(c, z) • x = d c x + a z x`. -/
def modOf {X : Type} [AddCommGroup X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) : Module S.H X where
  smul h x := α.d h.fst x + α.a h.snd x
  one_smul x := by
    show α.d 1 x + α.a 0 x = x
    rw [α.d_one, α.a_zerol, add_zero]
  mul_smul h h' x := by
    show α.d (h.fst * h'.fst) x + α.a (h.fst • h'.snd + MulOpposite.op h'.fst • h.snd) x =
      α.d h.fst (α.d h'.fst x + α.a h'.snd x) + α.a h.snd (α.d h'.fst x + α.a h'.snd x)
    have e1 : α.a (h.fst • h'.snd) x = α.d h.fst (α.a h'.snd x) := α.tgt h.fst h'.snd x
    have e2 : α.a (MulOpposite.op h'.fst • h.snd) x = α.a h.snd (α.d h'.fst x) := α.src h'.fst h.snd x
    rw [α.d_mul, α.a_addl, α.d_add, α.a_add, α.sq, add_zero, e1, e2, add_assoc]
  smul_zero h := by
    show α.d h.fst 0 + α.a h.snd 0 = 0
    rw [α.d_zero, α.a_zero, add_zero]
  smul_add h x y := by
    show α.d h.fst (x + y) + α.a h.snd (x + y) = (α.d h.fst x + α.a h.snd x) + (α.d h.fst y + α.a h.snd y)
    rw [α.d_add, α.a_add]
    abel
  add_smul h h' x := by
    show α.d (h.fst + h'.fst) x + α.a (h.snd + h'.snd) x =
      (α.d h.fst x + α.a h.snd x) + (α.d h'.fst x + α.a h'.snd x)
    rw [α.d_addl, α.a_addl]
    abel
  zero_smul x := by
    show α.d 0 x + α.a 0 x = 0
    rw [α.d_zerol, α.a_zerol, add_zero]

variable {X Y : Type} [AddCommGroup X] [Module S.H X] [AddCommGroup Y] [Module S.H Y]

/-- (c) Linear maps are equivariant maps, and conversely. -/
theorem equi_of_linear (f : X →ₗ[S.H] Y) : Equi (actOf S X) (actOf S Y) f.toAddMonoidHom :=
  ⟨fun _ x => map_smul f _ x, fun _ x => map_smul f _ x⟩

def linear_of_equi (h : X →+ Y) (hh : Equi (actOf S X) (actOf S Y) h) : X →ₗ[S.H] Y where
  toFun := h
  map_add' := map_add h
  map_smul' r x := by
    have e1 : h ((TrivSqZeroExt.inl r.fst : S.H) • x) = (TrivSqZeroExt.inl r.fst : S.H) • h x := hh.d _ _
    have e2 : h ((TrivSqZeroExt.inr r.snd : S.H) • x) = (TrivSqZeroExt.inr r.snd : S.H) • h x := hh.a _ _
    show h (r • x) = r • h x
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r, add_smul, add_smul, map_add, e1, e2]

/-- Indecomposability of a module follows from the indecomposability of its action. -/
theorem indecMod_of_indec (M : ModuleCat.{0} S.H) (h : Indec (actOf S M)) : P6HLAY.IndecMod M := by
  obtain ⟨⟨x, hx⟩, hI⟩ := h
  refine ⟨⟨⟨x, 0, hx⟩⟩, fun p q hpq => ?_⟩
  have hid : ∀ y : M, (p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq))
      ((p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq)) y) =
        (p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq)) y := fun y =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hpq
      (Submodule.linearProjOfIsCompl p q hpq y))
  rcases hI (p.subtype.comp (Submodule.linearProjOfIsCompl p q hpq)).toAddMonoidHom
    (equi_of_linear S _) hid with h0 | h1
  · left
    refine (Submodule.eq_bot_iff p).2 fun y hy => ?_
    have h2 : ((Submodule.linearProjOfIsCompl p q hpq y : p) : M) = y :=
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hpq ⟨y, hy⟩)
    exact h2.symm.trans (h0 y)
  · right
    refine (Submodule.eq_bot_iff q).2 fun y hy => ?_
    have h2 : ((Submodule.linearProjOfIsCompl p q hpq y : p) : M) = 0 :=
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hpq ⟨y, hy⟩)
    exact (h1 y).symm.trans h2

/-- The splitting of self-extensions of a module follows from the rigidity of its action. -/
theorem extZero_of_rigid (M : ModuleCat.{0} S.H) (h : Rigid (actOf S M)) : P6HLAY.ExtZero M M := by
  intro N f g fi gs ex
  have hex : ∀ y, g.toAddMonoidHom y = 0 ↔ ∃ x, f.toAddMonoidHom x = y := fun y => ex y
  obtain ⟨s, hs, hgs⟩ := h N (actOf S N) f.toAddMonoidHom g.toAddMonoidHom (equi_of_linear S f)
    (equi_of_linear S g) fi gs hex
  exact ⟨linear_of_equi S s hs, LinearMap.ext fun x => hgs x⟩

section colour
variable [DecidableEq B] [DecidableEq E]

theorem left_single (e : E) (z : K (S.m e)) :
    S.leftMap (Pi.single (S.tgt e) 1) * (Pi.single e z : S.A) = Pi.single e z := by
  funext e'
  by_cases h : e' = e
  · subst h
    show S.atTgt e' ((Pi.single (S.tgt e') 1 : S.D) (S.tgt e')) * (Pi.single e' z : S.A) e' =
      (Pi.single e' z : S.A) e'
    rw [Pi.single_eq_same, map_one, one_mul]
  · show S.atTgt e' ((Pi.single (S.tgt e) 1 : S.D) (S.tgt e')) * (Pi.single e z : S.A) e' =
      (Pi.single e z : S.A) e'
    rw [Pi.single_eq_of_ne h, mul_zero]

theorem right_single (e : E) (z : K (S.m e)) :
    S.rightMap (Pi.single (S.src e) 1) * (Pi.single e z : S.A) = Pi.single e z := by
  funext e'
  by_cases h : e' = e
  · subst h
    show S.atSrc e' ((Pi.single (S.src e') 1 : S.D) (S.src e')) * (Pi.single e' z : S.A) e' =
      (Pi.single e' z : S.A) e'
    rw [Pi.single_eq_same, map_one, one_mul]
  · show S.atSrc e' ((Pi.single (S.src e) 1 : S.D) (S.src e')) * (Pi.single e z : S.A) e' =
      (Pi.single e z : S.A) e'
    rw [Pi.single_eq_of_ne h, mul_zero]

/-- an arrow element supported at the edge `e` maps a module into its node at
`S.tgt e`, and its value depends only on the projection to the node at `S.src e`. -/
theorem sink_colour (M : ModuleCat.{0} S.H) (e : E) (z : K (S.m e)) (x : M) :
    (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • x ∈ S.node M (S.tgt e) ∧
    (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • x =
      (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • ((S.project M (S.src e) x : S.node M (S.src e)) : M) := by
  constructor
  · show S.corner (S.tgt e) 1 • ((TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • x) =
      (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • x
    rw [← mul_smul]
    have e1 : S.corner (S.tgt e) 1 * (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) =
        TrivSqZeroExt.inr (Pi.single e z : S.A) :=
      (TrivSqZeroExt.inl_mul_inr _ _).trans (congrArg TrivSqZeroExt.inr (left_single S e z))
    rw [e1]
  · show (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • x =
      (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) • (S.corner (S.src e) 1 • x)
    rw [← mul_smul]
    have e1 : (TrivSqZeroExt.inr (Pi.single e z : S.A) : S.H) * S.corner (S.src e) 1 =
        TrivSqZeroExt.inr (Pi.single e z : S.A) :=
      (TrivSqZeroExt.inr_mul_inl _ _).trans (congrArg TrivSqZeroExt.inr (right_single S e z))
    rw [e1]

/-- The colour idempotent of a bicoloured species: the sum of the vertex idempotents of the colour `false`
(the sources), when every arrow runs from colour `false` to colour `true`. -/
noncomputable def bipOf (col : B → Bool) (hs : ∀ e, col (S.src e) = false) (ht : ∀ e, col (S.tgt e) = true) :
    Bip S.leftMap.toRingHom S.rightMap.toRingHom where
  w := fun i => if col i = false then 1 else 0
  idem := by
    funext i
    show (if col i = false then (1 : K (S.d i)) else 0) * (if col i = false then 1 else 0) =
      if col i = false then 1 else 0
    by_cases h : col i = false
    · rw [if_pos h, one_mul]
    · rw [if_neg h, zero_mul]
  hr := by
    funext e
    show S.atSrc e (if col (S.src e) = false then 1 else 0) = 1
    rw [if_pos (hs e), map_one]
  hl := by
    funext e
    show S.atTgt e (if col (S.tgt e) = false then 1 else 0) = 0
    rw [if_neg (by rw [ht e]; decide), map_zero]

end colour
end FAMINB

namespace FAMINB
open P6Species FAMIN

section data
variable {B E : Type} (S : Spec B E)

/-- Step A(2): the vertex algebra of a species on finitely many vertices is semisimple. -/
theorem semisimpleD [Finite B] : IsSemisimpleRing S.D := FAMIN.semisimple_pi _

/-- Step A(1), source side: the dual-basis datum of the arrow bimodule over the source-side map. -/
theorem dualRight [Fintype E] [DecidableEq E] [DecidableEq B] : Nonempty (Dual S.rightMap.toRingHom) :=
  FAMIN.pi_dual (fun i => K (S.d i)) (fun e => K (S.m e)) S.src (fun e => (S.atSrc e).toRingHom)
    S.rightMap.toRingHom (fun _ _ => rfl)

/-- Step A(1), target side: the dual-basis datum of the arrow bimodule over the target-side map. -/
theorem dualLeft [Fintype E] [DecidableEq E] [DecidableEq B] : Nonempty (Dual S.leftMap.toRingHom) :=
  FAMIN.pi_dual (fun i => K (S.d i)) (fun e => K (S.m e)) S.tgt (fun e => (S.atTgt e).toRingHom)
    S.leftMap.toRingHom (fun _ _ => rfl)

/-- Step A(4): the action of the module of an action is the action. -/
theorem actOf_modOf {Z : Type} [AddCommGroup Z] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom Z) :
    @actOf B E S Z _ (modOf S α) = α := by
  refine Act.ext' ?_ ?_
  · funext c x
    show α.d c x + α.a 0 x = α.d c x
    rw [α.a_zerol, add_zero]
  · funext z x
    show α.d 0 x + α.a z x = α.a z x
    rw [α.d_zerol, zero_add]

/-- Step A(4): an indecomposable module has an indecomposable action (the converse of `indecMod_of_indec`). -/
theorem indec_of_indecMod (M : ModuleCat.{0} S.H) (h : P6HLAY.IndecMod M) : Indec (actOf S M) := by
  obtain ⟨hn, hI⟩ := h
  haveI := hn
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine ⟨⟨x, hx⟩, fun e he hee => ?_⟩
  let f : M →ₗ[S.H] M := linear_of_equi S e he
  have hff : ∀ y, f (f y) = f y := hee
  have hc : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    refine IsCompl.of_eq ?_ ?_
    · refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨⟨x', rfl⟩, hk⟩ := Submodule.mem_inf.1 hy
      have h0 : f (f x') = 0 := LinearMap.mem_ker.1 hk
      rw [← hff x']
      exact h0
    · refine Submodule.eq_top_iff'.2 fun z => ?_
      refine Submodule.mem_sup.2 ⟨f z, ⟨z, rfl⟩, z - f z, ?_, by abel⟩
      show f (z - f z) = 0
      rw [map_sub, hff, sub_self]
  rcases hI _ _ hc with h0 | h1
  · left
    intro y
    have hy : f y ∈ LinearMap.range f := ⟨y, rfl⟩
    rw [h0] at hy
    exact (Submodule.mem_bot _).1 hy
  · right
    intro y
    have hy : f y - y ∈ LinearMap.ker f := by
      show f (f y - y) = 0
      rw [map_sub, hff, sub_self]
    rw [h1] at hy
    exact sub_eq_zero.1 ((Submodule.mem_bot _).1 hy)

/-- Step A(4): isomorphic actions give isomorphic modules. -/
theorem iso_of_iso (M N : ModuleCat.{0} S.H) (h : Iso (actOf S M) (actOf S N)) : Nonempty (M ≅ N) := by
  obtain ⟨e, he⟩ := h
  exact ⟨(LinearEquiv.ofBijective (linear_of_equi S e.toAddMonoidHom he) e.bijective).toModuleIso⟩

end data
end FAMINB

namespace FAMINB
open P6Species FAMIN

section endobjects
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] (S : Spec B E)

/-- The species of a Spec with a bicolouring, with its dual data on both sides (chosen). -/
noncomputable def sysOf (col : B → Bool) (hs : ∀ e, col (S.src e) = false) (ht : ∀ e, col (S.tgt e) = true) :
    Sys (fun i => K (S.d i)) S.A :=
  ⟨S.leftMap.toRingHom, S.rightMap.toRingHom, bipOf S col hs ht, Classical.choice (dualRight S),
    Classical.choice (dualLeft S)⟩

/-- The module over the species algebra of an action: the end object of a reflection sequence. -/
noncomputable def objOf {X : Type} [AddCommGroup X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) :
    ModuleCat.{0} S.H := @ModuleCat.of S.H _ X _ (modOf S α)

/-- Step E, the fields `finite`, `indec` and `rigid` of the family for the module of a member of a class. -/
theorem cls_fields (col : B → Bool) (hs : ∀ e, col (S.src e) = false) (ht : ∀ e, col (S.tgt e) = true)
    (j : B) (r : ℕ) {X : Type} [AddCommGroup X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X)
    (h : Cls j r (sysOf S col hs ht) X α) :
    Module.Finite S.H (objOf S α) ∧ P6HLAY.IndecMod (objOf S α) ∧ P6HLAY.ExtZero (objOf S α) (objOf S α) := by
  haveI : IsSemisimpleRing (∀ i, K (S.d i)) := semisimpleD S
  have hf : Finite X := Cls.finite j r (sysOf S col hs ht) X α h
  have hi : Indec (@actOf B E S X _ (modOf S α)) := by
    rw [actOf_modOf]
    exact Cls.indec j r (sysOf S col hs ht) X α h
  have hr : Rigid (@actOf B E S X _ (modOf S α)) := by
    rw [actOf_modOf]
    exact Cls.rigid j r (sysOf S col hs ht) X α h
  refine ⟨?_, indecMod_of_indec S (objOf S α) hi, extZero_of_rigid S (objOf S α) hr⟩
  haveI : Finite (objOf S α) := hf
  exact Module.Finite.of_finite

/-- Step E: isomorphic actions have isomorphic modules. -/
theorem objOf_iso {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) (γ : Act S.leftMap.toRingHom S.rightMap.toRingHom Y)
    (h : Iso α γ) : Nonempty (objOf S α ≅ objOf S γ) := by
  refine iso_of_iso S (objOf S α) (objOf S γ) ?_
  show Iso (@actOf B E S X _ (modOf S α)) (@actOf B E S Y _ (modOf S γ))
  rw [actOf_modOf, actOf_modOf]
  exact h

end endobjects
end FAMINB

namespace FAMINB
open P6Species FAMIN

section endobjects2
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] (S : Spec B E)

/-- Step E, for the coverage: a module whose action is isomorphic to an action is isomorphic to its module. -/
theorem iso_objOf (M : ModuleCat.{0} S.H) {X : Type} [AddCommGroup X]
    (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) (h : Iso (actOf S M) α) :
    Nonempty (M ≅ objOf S α) := by
  refine iso_of_iso S M (objOf S α) ?_
  show Iso (actOf S M) (@actOf B E S X _ (modOf S α))
  rw [actOf_modOf]
  exact h

/-- Step C, the bridge of the vertex parts: the part of a finite action fixed by the vertex idempotent at `v` has
`(card of the vertex field) ^ (dimension vector of the module at v)` elements. -/
theorem card_node {X : Type} [AddCommGroup X] [Finite X]
    (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X) (v : B) :
    Nat.card (α.node (Pi.single v 1)) = Nat.card (K (S.d v)) ^ S.dimv (objOf S α) v := by
  have hmem : ∀ x : X, x ∈ α.node (Pi.single v 1) ↔ x ∈ S.node (objOf S α) v := by
    intro x
    show α.d (Pi.single v 1) x = x ↔ α.d (Pi.single v 1) x + α.a 0 x = x
    rw [α.a_zerol, add_zero]
  have e1 : Nat.card (α.node (Pi.single v 1)) = Nat.card (S.node (objOf S α) v) :=
    Nat.card_congr (Equiv.subtypeEquivRight hmem)
  haveI : Finite (objOf S α) := ‹Finite X›
  haveI : Fintype (K (S.d v)) := Fintype.ofFinite _
  haveI : Fintype (S.node (objOf S α) v) := Fintype.ofFinite _
  rw [e1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

end endobjects2
end FAMINB

namespace FAMROOTS
open F16 P6P34.Alternating

section roots
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

/-- the product of the reflections of colour `b` sends a simple root of colour `b` to its negative. -/
theorem col_simple {b : Bool} {j : B} (hj : χ.colour j = b) :
    col χ b (F16.simpleRoot j) = -F16.simpleRoot j :=
  F20.TauApi.TauInt.prod_simpleRoot_self cs (F44.Bridge.to20 χ) hj

/-- a positive root that is no simple root of colour `b` is sent to a positive root. -/
theorem col_pos (b : Bool) {x : B →₀ ℝ} (hx : x ∈ F16.positiveRoots cs)
    (hne : ∀ i, χ.colour i = b → x ≠ F16.simpleRoot i) : col χ b x ∈ F16.positiveRoots cs :=
  F20.TauApi.prod_mem_positiveRoots cs (F44.Bridge.to20 χ) b x hx hne

/-- The colour products send roots to roots. -/
theorem col_root (b : Bool) {x : B →₀ ℝ} (hx : x ∈ F16.roots cs) : col χ b x ∈ F16.roots cs :=
  F16.Glue.geometricRepresentation_mem_roots cs (χ.prod b) hx

/-- a root with nonnegative coordinates is a positive root. -/
theorem pos_of_nonneg {x : B →₀ ℝ} (hx : x ∈ F16.roots cs) (h : ∀ i, 0 ≤ x i) : x ∈ F16.positiveRoots cs :=
  ⟨hx, h⟩

end roots
end FAMROOTS

namespace FAMROOTS
open F16 P6P34.Alternating Classical

section walk
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem form_smul_self (y : B →₀ ℝ) (u : ℝ) :
    F16.CoxeterMatrix.geometricForm M (u • y) (u • y) = u * u * F16.CoxeterMatrix.geometricForm M y y := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- a root, a positive multiple of which is a positive multiple of a simple root, is that simple root. -/
theorem root_eq_simple {x : B →₀ ℝ} (hx : x ∈ F16.roots cs) {u c : ℝ} (hu : 0 < u) (hc : 0 < c) {v : B}
    (h : u • x = c • F16.simpleRoot v) : x = F16.simpleRoot v := by
  obtain ⟨w, i, rfl⟩ := hx
  have h2 := form_smul_self (M := M) (ρ w (F16.simpleRoot i)) u
  rw [F16.Glue.geometricForm_root_self cs w i, mul_one] at h2
  have h3 := form_smul_self (M := M) (F16.simpleRoot v) c
  rw [F16.Glue.geometricForm_simpleRoot_self, mul_one] at h3
  rw [h] at h2
  have e : c * c = u * u := h3.symm.trans h2
  have h5 : (u - c) * (u + c) = 0 := by linear_combination -e
  have huc : u = c := by
    rcases mul_eq_zero.mp h5 with h6 | h6
    · linarith
    · linarith
  rw [huc] at h
  exact smul_right_injective (B →₀ ℝ) (ne_of_gt hc) h

/-- The alternating walk: `alt χ b k x` applies `k` colour products to `x`, the first one of colour `b`. -/
noncomputable def alt : Bool → ℕ → (B →₀ ℝ) → (B →₀ ℝ)
  | _, 0, x => x
  | b, k + 1, x => alt (!b) k (col χ b x)

/-- The colour of the step number `k` of a walk that starts with the colour `b`. -/
def swp : Bool → ℕ → Bool
  | b, 0 => b
  | b, k + 1 => swp (!b) k

theorem alt_zero (b : Bool) (x : B →₀ ℝ) : alt χ b 0 x = x := rfl

theorem alt_succ (b : Bool) (k : ℕ) (x : B →₀ ℝ) : alt χ b (k + 1) x = alt χ (!b) k (col χ b x) := rfl

theorem alt_succ' (b : Bool) (k : ℕ) (x : B →₀ ℝ) : alt χ b (k + 1) x = col χ (swp b k) (alt χ b k x) := by
  induction k generalizing b x with
  | zero => rfl
  | succ k ih => exact ih (!b) (col χ b x)

theorem alt_root (b : Bool) (k : ℕ) {x : B →₀ ℝ} (hx : x ∈ F16.roots cs) : alt χ b k x ∈ F16.roots cs := by
  induction k generalizing b x with
  | zero => exact hx
  | succ k ih => exact ih (!b) (col_root χ b hx)

theorem alt_two (b : Bool) (k : ℕ) (x : B →₀ ℝ) : alt χ b (k + 2) x = alt χ b k (col χ (!b) (col χ b x)) := by
  show alt χ (!(!b)) k (col χ (!b) (col χ b x)) = _
  rw [Bool.not_not]

theorem alt_even (b : Bool) (k : ℕ) (x : B →₀ ℝ) :
    alt χ b (2 * k) x = ρ ((χ.prod (!b) * χ.prod b) ^ k) x := by
  induction k generalizing x with
  | zero =>
    show x = ρ ((χ.prod (!b) * χ.prod b) ^ 0) x
    rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, alt_two, ih, pow_succ, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_mul_apply]
    rfl

/-- The orbit sum of a group element without a fixed vector is zero. -/
theorem orbit_sum (w : W) (hinj : ∀ y : B →₀ ℝ, ρ w y = y → y = 0) (x : B →₀ ℝ) :
    ∑ k ∈ Finset.range (orderOf w), ρ (w ^ k) x = 0 := by
  apply hinj
  rw [map_sum]
  have h1 : ∀ k, ρ w (ρ (w ^ k) x) = ρ (w ^ (k + 1)) x := by
    intro k
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply]
  simp only [h1]
  have h2 := Finset.sum_range_succ (fun k => ρ (w ^ k) x) (orderOf w)
  have h3 := Finset.sum_range_succ' (fun k => ρ (w ^ k) x) (orderOf w)
  simp only [pow_orderOf_eq_one, pow_zero] at h2 h3
  exact add_right_cancel (h3.symm.trans h2)

theorem exists_neg (w : W) (hinj : ∀ y : B →₀ ℝ, ρ w y = y → y = 0) {x : B →₀ ℝ} (hx : x ≠ 0)
    (hnn : ∀ i, 0 ≤ x i) : ∃ k, k < orderOf w ∧ ∃ i, ρ (w ^ k) x i < 0 := by
  by_contra hcon
  push_neg at hcon
  apply hx
  ext i
  have hs : ∑ k ∈ Finset.range (orderOf w), (ρ (w ^ k) x) i = 0 := by
    rw [← Finsupp.finsetSum_apply, orbit_sum w hinj x]
    rfl
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k hk => hcon k (Finset.mem_range.mp hk) i)).mp hs 0 (Finset.mem_range.mpr (orderOf_pos w))
  rw [pow_zero, F16.Glue.geometricRepresentation_one_apply] at h0
  simpa using h0

theorem prod_swap_mul (b : Bool) : (χ.prod b * χ.prod (!b)) * (χ.prod (!b) * χ.prod b) = 1 := by
  rw [mul_assoc, ← mul_assoc (χ.prod (!b)), F44.Bridge.prod_mul_self, one_mul, F44.Bridge.prod_mul_self]

theorem cox_inj (b : Bool) : ∀ y : B →₀ ℝ, ρ (χ.prod (!b) * χ.prod b) y = y → y = 0 := by
  have hf : ∀ y : B →₀ ℝ, ρ (χ.prod true * χ.prod false) y = y → y = 0 := by
    intro y hy
    apply (F16.one_sub_cox_bijective cs χ).1.1
    rw [map_zero, LinearMap.sub_apply, LinearMap.id_apply, hy, sub_self]
  cases b
  · exact hf
  · intro y hy
    apply hf y
    have hy' : ρ (χ.prod false * χ.prod true) y = y := hy
    have h2 := congrArg (ρ (χ.prod true * χ.prod false)) hy'
    rw [← F16.Glue.geometricRepresentation_mul_apply] at h2
    have h1 : (χ.prod true * χ.prod false) * (χ.prod false * χ.prod true) = 1 := prod_swap_mul χ true
    rw [h1, F16.Glue.geometricRepresentation_one_apply] at h2
    exact h2.symm

theorem order_swap (b : Bool) :
    orderOf (χ.prod (!b) * χ.prod b) = orderOf (χ.prod true * χ.prod false) := by
  cases b
  · rfl
  · have h : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ :=
      eq_inv_of_mul_eq_one_left (prod_swap_mul χ false)
    show orderOf (χ.prod false * χ.prod true) = _
    rw [h, orderOf_inv]

/-- The stopping predicate: within `n` steps the walk from `x` with first colour `b` has a negative coordinate. -/
def Stops (b : Bool) (x : B →₀ ℝ) (n : ℕ) : Prop := ∃ m, m ≤ n ∧ ∃ i, alt χ b m x i < 0

theorem Stops.mono {b : Bool} {x : B →₀ ℝ} {n n' : ℕ} (h : Stops χ b x n) (hn : n ≤ n') : Stops χ b x n' := by
  obtain ⟨m, hm, hi⟩ := h
  exact ⟨m, hm.trans hn, hi⟩

theorem stops_zero {b : Bool} {x : B →₀ ℝ} : Stops χ b x 0 ↔ ∃ i, x i < 0 := by
  constructor
  · rintro ⟨m, hm, i, hi⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨0, le_refl 0, i, hi⟩

theorem stops_succ {b : Bool} {x : B →₀ ℝ} {n : ℕ} :
    Stops χ b x (n + 1) ↔ (∃ i, x i < 0) ∨ Stops χ (!b) (col χ b x) n := by
  constructor
  · rintro ⟨m, hm, i, hi⟩
    cases m with
    | zero => exact Or.inl ⟨i, hi⟩
    | succ m => exact Or.inr ⟨m, Nat.le_of_succ_le_succ hm, i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨m, hm, i, hi⟩)
    · exact ⟨0, Nat.zero_le _, i, hi⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm, i, hi⟩

/-- a nonzero vector with nonnegative coordinates gets a negative coordinate within
twice the order of the bipartite Coxeter element many alternating steps, whatever the first colour. -/
theorem stops_of_nonneg (b : Bool) {x : B →₀ ℝ} (hx : x ≠ 0) (hnn : ∀ i, 0 ≤ x i) :
    Stops χ b x (2 * orderOf (χ.prod true * χ.prod false)) := by
  obtain ⟨k, hk, i, hi⟩ := exists_neg (χ.prod (!b) * χ.prod b) (cox_inj χ b) hx hnn
  rw [order_swap χ b] at hk
  refine ⟨2 * k, by omega, i, ?_⟩
  rw [alt_even]
  exact hi

/-- Stopping data of a positive root: the walk from a positive root `x` stays in the positive roots up to a step `r` at
which it is a simple root of the colour of that step. -/
theorem exists_stop (b : Bool) {x : B →₀ ℝ} (hx : x ∈ F16.positiveRoots cs) :
    ∃ (r : ℕ) (j : B), r < 2 * orderOf (χ.prod true * χ.prod false) ∧
      (∀ k, k ≤ r → alt χ b k x ∈ F16.positiveRoots cs) ∧
      alt χ b r x = F16.simpleRoot j ∧ χ.colour j = swp b r := by
  have hne : x ≠ 0 := F16.Glue.root_ne_zero cs hx.1
  obtain ⟨m, hm, i, hi⟩ := stops_of_nonneg χ b hne hx.2
  have hex : ∃ m, alt χ b m x ∉ F16.positiveRoots cs := ⟨m, fun h => not_le.mpr hi (h.2 i)⟩
  obtain ⟨r1, hr1, hmin, hle⟩ : ∃ r1, alt χ b r1 x ∉ F16.positiveRoots cs ∧
      (∀ k, k < r1 → alt χ b k x ∈ F16.positiveRoots cs) ∧ r1 ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk),
      Nat.find_min' hex (fun h => not_le.mpr hi (h.2 i))⟩
  cases r1 with
  | zero => exact (hr1 hx).elim
  | succ r =>
    rw [alt_succ'] at hr1
    have hpos := hmin r (Nat.lt_succ_self r)
    have hsim : ¬ ∀ i, χ.colour i = swp b r → alt χ b r x ≠ F16.simpleRoot i :=
      fun h => hr1 (col_pos χ (swp b r) hpos h)
    push_neg at hsim
    obtain ⟨j, hj, hjx⟩ := hsim
    exact ⟨r, j, by omega, fun k hk => hmin k (Nat.lt_succ_of_le hk), hjx, hj⟩

/-- The stopping data of a vector are unique. -/
theorem stop_unique (b : Bool) {x : B →₀ ℝ} {r r' : ℕ} {j j' : B}
    (h1 : ∀ k, k ≤ r → alt χ b k x ∈ F16.positiveRoots cs) (h2 : alt χ b r x = F16.simpleRoot j)
    (h3 : χ.colour j = swp b r)
    (h1' : ∀ k, k ≤ r' → alt χ b k x ∈ F16.positiveRoots cs) (h2' : alt χ b r' x = F16.simpleRoot j')
    (h3' : χ.colour j' = swp b r') : r = r' ∧ j = j' := by
  have key : ∀ {r r' : ℕ} {j : B}, alt χ b r x = F16.simpleRoot j → χ.colour j = swp b r →
      (∀ k, k ≤ r' → alt χ b k x ∈ F16.positiveRoots cs) → ¬ r < r' := by
    intro r r' j e c p hlt
    have hp := p (r + 1) hlt
    rw [alt_succ', e, col_simple χ c] at hp
    have h0 := hp.2 j
    rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h0
    linarith
  have hr : r = r' := le_antisymm (not_lt.mp (key h2' h3' h1)) (not_lt.mp (key h2 h3 h1'))
  subst hr
  refine ⟨rfl, ?_⟩
  have h4 := h2.symm.trans h2'
  by_contra hne
  have h5 := congrArg (fun v : B →₀ ℝ => v j) h4
  simp [F16.simpleRoot, Finsupp.single_apply, hne, Ne.symm hne] at h5

end walk
end FAMROOTS

namespace FAMROOTS
open F16 P6P34.Alternating Classical

section scaled
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

theorem col_apply (b : Bool) (x : B →₀ ℝ) (j : B) :
    col χ b x j = x j - (if χ.colour j = b then 2 * G (α j) x else 0) := by
  rw [col, F44.Bridge.prod_apply]
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_filter]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [F16.Glue.simpleRoot_apply_self]
  · intro i _ h
    simp [F16.simpleRoot, h]
  · simp

variable {d : B → ℕ} {t : B → ℝ}

theorem onRay_col (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    (b : Bool) {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (hsrc : ∀ j, χ.colour j ≠ b → n' j = n j)
    (hsink : ∀ j, χ.colour j = b → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :
    P6RAY.OnRay t (col χ b x) u n' := by
  unfold P6RAY.OnRay at hn ⊢
  intro j
  rw [col_apply]
  by_cases hj : χ.colour j = b
  · rw [if_pos hj, P6RAY.form_sum]
    have h1 : ((d j : ℝ) * (n' j : ℝ) + (d j : ℝ) * (n j : ℝ)) =
        -∑ i ∈ Finset.univ.erase j,
          ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) * (n i : ℝ) := by
      have h0 := congrArg (fun z : ℤ => (z : ℝ)) (hsink j hj)
      push_cast at h0 ⊢
      exact h0
    have h2 : ((d j : ℝ) * (n' j : ℝ) + (d j : ℝ) * (n j : ℝ)) =
        -∑ i ∈ Finset.univ.erase j, (2 * t i * t j * G (α j) (α i)) * (n i : ℝ) := by
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [he i j, F16.Glue.geometricForm_comm (M := M) (α i) (α j)]
    have h3 : ∑ i, x i * G (α j) (α i) =
        x j * G (α j) (α j) + ∑ i ∈ Finset.univ.erase j, x i * G (α j) (α i) :=
      (Finset.add_sum_erase Finset.univ (fun i => x i * G (α j) (α i)) (Finset.mem_univ j)).symm
    have h4 : 2 * t j * (u * ∑ i ∈ Finset.univ.erase j, x i * G (α j) (α i)) =
        ∑ i ∈ Finset.univ.erase j, (2 * t i * t j * G (α j) (α i)) * (n i : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h := hn i
      calc 2 * t j * (u * (x i * G (α j) (α i))) = 2 * t j * ((u * x i) * G (α j) (α i)) := by ring
        _ = 2 * t j * (((n i : ℝ) * t i) * G (α j) (α i)) := by rw [← h]
        _ = (2 * t i * t j * G (α j) (α i)) * (n i : ℝ) := by ring
    rw [← h4] at h2
    apply mul_left_cancel₀ (ne_of_gt (ht j))
    rw [h3, F16.Glue.geometricForm_simpleRoot_self, mul_one]
    have hd := hs j
    have hj0 := hn j
    linear_combination ((n' j : ℝ) + (n j : ℝ)) * hd + h2 - t j * hj0
  · rw [if_neg hj, sub_zero, hsrc j hj]
    exact hn j

/-- A sum over the arrows as a double sum over the vertices. -/
theorem sum_arrow (F : B → B → ℤ) :
    ∑ a : P6Species.Arrow χ, F a.val.1 a.val.2 =
      ∑ i, ∑ k, if ((F36.coxeterGraph M).Adj i k ∧ χ.colour i = false) then F i k else 0 := by
  have h1 : ∑ a : P6Species.Arrow χ, F a.val.1 a.val.2 =
      ∑ p ∈ Finset.univ.filter (fun p : B × B => (F36.coxeterGraph M).Adj p.1 p.2 ∧ χ.colour p.1 = false),
        F p.1 p.2 :=
    (Finset.sum_subtype _ (fun p => by simp) (fun p : B × B => F p.1 p.2)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]

theorem same_false (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j)) {i j : B} (hij : i ≠ j)
    (hi : χ.colour i = false) (hj : χ.colour j = false) : M i j = 2 := by
  by_contra hM
  have hM' : ¬ M j i = 2 := by rw [M.symmetric j i]; exact hM
  have hG : G (α i) (α j) = 0 :=
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hi.trans hj.symm)
  have h := he i j
  rw [hG, mul_zero] at h
  have h0 : P6SCALE.euler χ d i j + P6SCALE.euler χ d j i = 0 := by exact_mod_cast h
  have hdi : 0 < d i := by
    have h9 : (0 : ℝ) < (d i : ℝ) := by rw [← hs i]; exact pow_pos (ht i) 2
    exact_mod_cast h9
  have hi' : ¬ (χ.colour i = true) := by simp [hi]
  have hj' : ¬ (χ.colour j = true) := by simp [hj]
  unfold P6SCALE.euler at h0
  rw [if_neg hij, if_neg hM, if_neg hi', if_neg (Ne.symm hij), if_neg hM', if_neg hj'] at h0
  have h7 := le_max_left (d i) (d j)
  omega

/-- The arrow sum at a vertex of colour true (a sink of the given orientation) in Euler form. -/
theorem arrows_true (n : B → ℕ) {j : B} (hj : χ.colour j = true) :
    (∑ a : P6Species.Arrow χ,
      if a.val.2 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.1 : ℤ) else 0) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ) := by
  refine (sum_arrow χ (fun i k => if k = j then ((max (d i) (d k) : ℕ) : ℤ) * (n i : ℤ) else 0)).trans ?_
  let g : B → ℤ := fun i => if ((F36.coxeterGraph M).Adj i j ∧ χ.colour i = false) then
    ((max (d i) (d j) : ℕ) : ℤ) * (n i : ℤ) else 0
  have inner : ∀ i, (∑ k, if ((F36.coxeterGraph M).Adj i k ∧ χ.colour i = false) then
      (if k = j then ((max (d i) (d k) : ℕ) : ℤ) * (n i : ℤ) else 0) else 0) = g i := by
    intro i
    rw [Finset.sum_eq_single j]
    · simp [g]
    · intro k _ hk
      simp [hk]
    · simp
  have hjj : g j = 0 := by simp [g]
  have e1 : ∑ i, g i = ∑ i ∈ Finset.univ.erase j, g i := (Finset.sum_erase Finset.univ hjj).symm
  have e2 : ∀ i ∈ Finset.univ.erase j,
      g i = -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hM : M i j = 2
    · have hM' : M j i = 2 := by rw [M.symmetric j i]; exact hM
      simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM']
    · have hM' : ¬ M j i = 2 := by rw [M.symmetric j i]; exact hM
      cases hc : χ.colour i <;>
        simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM', hc, hj]
  calc _ = ∑ i, g i := Finset.sum_congr rfl (fun i _ => inner i)
    _ = ∑ i ∈ Finset.univ.erase j, g i := e1
    _ = ∑ i ∈ Finset.univ.erase j, -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :=
      Finset.sum_congr rfl e2
    _ = _ := Finset.sum_neg_distrib _

/-- The arrow sum at a vertex of colour false (a sink of the reversed orientation) in Euler form. -/
theorem arrows_false (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j)) (n : B → ℕ) {j : B} (hj : χ.colour j = false) :
    (∑ a : P6Species.Arrow χ,
      if a.val.1 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.2 : ℤ) else 0) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ) := by
  refine (sum_arrow χ (fun i k => if i = j then ((max (d i) (d k) : ℕ) : ℤ) * (n k : ℤ) else 0)).trans ?_
  let g : B → ℤ := fun k => if (F36.coxeterGraph M).Adj j k then
    ((max (d j) (d k) : ℕ) : ℤ) * (n k : ℤ) else 0
  have outer : (∑ i, ∑ k, if ((F36.coxeterGraph M).Adj i k ∧ χ.colour i = false) then
      (if i = j then ((max (d i) (d k) : ℕ) : ℤ) * (n k : ℤ) else 0) else 0) = ∑ k, g k := by
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [g, hj]
    · intro i _ hi
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [hi]
    · simp
  have hjj : g j = 0 := by simp [g]
  have e1 : ∑ k, g k = ∑ k ∈ Finset.univ.erase j, g k := (Finset.sum_erase Finset.univ hjj).symm
  have e2 : ∀ i ∈ Finset.univ.erase j,
      g i = -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hM : M i j = 2
    · have hM' : M j i = 2 := by rw [M.symmetric j i]; exact hM
      simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM']
    · have hM' : ¬ M j i = 2 := by rw [M.symmetric j i]; exact hM
      have hc : χ.colour i = true := by
        by_contra hcf
        exact hM (same_false χ ht hs he hij (by simpa using hcf) hj)
      simp [g, P6SCALE.euler, F36.Glue.coxeterGraph_adj_iff, hij, Ne.symm hij, hM, hM', hc, hj]
  calc _ = ∑ k, g k := outer
    _ = ∑ k ∈ Finset.univ.erase j, g k := e1
    _ = ∑ i ∈ Finset.univ.erase j, -((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :=
      Finset.sum_congr rfl e2
    _ = _ := Finset.sum_neg_distrib _

end scaled
end FAMROOTS

namespace FAMROOTS
open F16 P6P34.Alternating Classical

section ray
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
variable {d : B → ℕ} {t : B → ℝ}

theorem onRay_col_true (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (hsrc : ∀ j, χ.colour j = false → n' j = n j)
    (hsink : ∀ j, χ.colour j = true → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      ∑ a : P6Species.Arrow χ,
        if a.val.2 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.1 : ℤ) else 0) :
    P6RAY.OnRay t (col χ true x) u n' :=
  onRay_col χ ht hs he true hn (fun j hj => hsrc j (by simpa using hj))
    (fun j hj => (hsink j hj).trans (arrows_true χ n hj))

theorem onRay_col_false (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (hsrc : ∀ j, χ.colour j = true → n' j = n j)
    (hsink : ∀ j, χ.colour j = false → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      ∑ a : P6Species.Arrow χ,
        if a.val.1 = j then ((max (d a.val.1) (d a.val.2) : ℕ) : ℤ) * (n a.val.2 : ℤ) else 0) :
    P6RAY.OnRay t (col χ false x) u n' :=
  onRay_col χ ht hs he false hn (fun j hj => hsrc j (by simpa using hj))
    (fun j hj => (hsink j hj).trans (arrows_false χ ht hs he n hj))

theorem col_smul (b : Bool) (c : ℝ) (x : B →₀ ℝ) : col χ b (c • x) = c • col χ b x := by
  unfold col
  exact map_smul _ c x

theorem alt_smul (b : Bool) (k : ℕ) (c : ℝ) (x : B →₀ ℝ) : alt χ b k (c • x) = c • alt χ b k x := by
  induction k generalizing b x with
  | zero => rfl
  | succ k ih =>
    show alt χ (!b) k (col χ b (c • x)) = c • alt χ (!b) k (col χ b x)
    rw [col_smul, ih]

/-- A vector whose walk ends at a multiple of a simple root is that multiple of a root with the same walk. -/
theorem alt_eq_smul_simple {b : Bool} {r : ℕ} {z : B →₀ ℝ} {c : ℝ} {j : B}
    (h : alt χ b r z = c • F16.simpleRoot j) :
    ∃ x, x ∈ F16.roots cs ∧ z = c • x ∧ alt χ b r x = F16.simpleRoot j := by
  induction r generalizing b z with
  | zero => exact ⟨F16.simpleRoot j, F16.Glue.simpleRoot_mem_roots cs j, h, rfl⟩
  | succ r ih =>
    obtain ⟨x', hx', hz, hw⟩ := ih (b := !b) (z := col χ b z) h
    refine ⟨col χ b x', col_root χ b hx', ?_, ?_⟩
    · rw [← col_smul, ← hz, col_col]
    · show alt χ (!b) r (col χ b (col χ b x')) = F16.simpleRoot j
      rw [col_col]
      exact hw

/-- A walk of vectors with nonnegative coordinates that ends at a positive multiple of a simple root starts at that
multiple of a positive root, whose walk stays in the positive roots and ends at the simple root. -/
theorem stop_of_walk {b : Bool} {r : ℕ} {z : B →₀ ℝ} {c : ℝ} (hc : 0 < c) {j : B}
    (h : alt χ b r z = c • F16.simpleRoot j) (hnn : ∀ k, k ≤ r → ∀ i, 0 ≤ alt χ b k z i) :
    ∃ x, x ∈ F16.positiveRoots cs ∧ z = c • x ∧
      (∀ k, k ≤ r → alt χ b k x ∈ F16.positiveRoots cs) ∧ alt χ b r x = F16.simpleRoot j := by
  obtain ⟨x, hx, hz, hw⟩ := alt_eq_smul_simple χ h
  have key : ∀ k, k ≤ r → alt χ b k x ∈ F16.positiveRoots cs := by
    intro k hk
    refine ⟨alt_root χ b k hx, fun i => ?_⟩
    have h1 := hnn k hk i
    rw [hz, alt_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    by_contra hlt
    exact absurd h1 (not_le.mpr (mul_neg_of_pos_of_neg hc (not_le.mp hlt)))
  exact ⟨x, key 0 (Nat.zero_le r), hz, key, hw⟩

/-- The scaled vector of a dimension vector: coordinates `n i * t i`. -/
noncomputable def zvec (t : B → ℝ) (n : B → ℕ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun i => (n i : ℝ) * t i)

theorem zvec_apply (n : B → ℕ) (i : B) : zvec t n i = (n i : ℝ) * t i := by simp [zvec]

theorem onRay_zvec (n : B → ℕ) : P6RAY.OnRay t (zvec t n) 1 n := fun i => by rw [one_mul, zvec_apply]

theorem onRay_unique {x y : B →₀ ℝ} {u : ℝ} {n : B → ℕ} (hu : u ≠ 0) (hx : P6RAY.OnRay t x u n)
    (hy : P6RAY.OnRay t y u n) : x = y := by
  ext i
  exact mul_left_cancel₀ hu ((hx i).symm.trans (hy i))

theorem onRay_smul {x : B →₀ ℝ} {u : ℝ} {n : B → ℕ} (hx : P6RAY.OnRay t x u n) : zvec t n = u • x := by
  ext i
  rw [zvec_apply, Finsupp.smul_apply, smul_eq_mul]
  exact hx i

theorem zvec_nonneg (ht : ∀ i, 0 < t i) (n : B → ℕ) (i : B) : 0 ≤ zvec t n i := by
  rw [zvec_apply]
  exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (ht i))

theorem zvec_ne_zero (ht : ∀ i, 0 < t i) {n : B → ℕ} {i : B} (hi : n i ≠ 0) : zvec t n ≠ 0 := by
  intro h
  have h1 : zvec t n i = 0 := by rw [h]; rfl
  rw [zvec_apply] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hi (by exact_mod_cast h2)
  · exact (ne_of_gt (ht i)) h2

/-- The scaled vector of the simple object at `j` is `t j` times the simple root. -/
theorem zvec_single (j : B) : zvec t (Pi.single j 1) = t j • F16.simpleRoot j := by
  ext i
  rw [zvec_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp [F16.Glue.simpleRoot_apply_self]
  · simp [F16.simpleRoot, Finsupp.single_apply, h, Ne.symm h]

/-- the scaled vector of the reflected dimension vector is the colour product of the scaled
vector. -/
theorem zvec_col (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ d i j + P6SCALE.euler χ d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    (b : Bool) {n n' : B → ℕ} (hsrc : ∀ j, χ.colour j ≠ b → n' j = n j)
    (hsink : ∀ j, χ.colour j = b → ((d j : ℤ) * (n' j : ℤ) + (d j : ℤ) * (n j : ℤ)) =
      -∑ i ∈ Finset.univ.erase j, (P6SCALE.euler χ d i j + P6SCALE.euler χ d j i) * (n i : ℤ)) :
    zvec t n' = col χ b (zvec t n) :=
  onRay_unique one_ne_zero (onRay_zvec n') (onRay_col χ ht hs he b (onRay_zvec n) hsrc hsink)

end ray
end FAMROOTS

namespace FAMROOTS
open F16 P6P34.Alternating Classical

section cards
variable {B : Type} [Fintype B] [DecidableEq B]

/-- From cardinalities to exponents: if the vertex parts have `(2 ^ d i) ^ n i` and `(2 ^ d i) ^ n' i` elements, the
edge `e` has degree `r e` over its source side, and the count of the edge-count lemma holds at `j`, then the exponent
identity holds at `j`. -/
theorem exponent_of_card {E : Type} [Fintype E] (src tgt : E → B) (m r : E → ℕ) (d : B → ℕ)
    (c c' n n' : B → ℕ) (hc : ∀ i, c i = (2 ^ d i) ^ n i) (hc' : ∀ i, c' i = (2 ^ d i) ^ n' i)
    (hr : ∀ e, 2 ^ m e = (2 ^ d (src e)) ^ r e) (j : B)
    (h : c' j * c j = ∏ e ∈ Finset.univ.filter (fun e => tgt e = j), c (src e) ^ r e) :
    d j * n' j + d j * n j = ∑ e ∈ Finset.univ.filter (fun e => tgt e = j), m e * n (src e) := by
  have h1 : c' j * c j = 2 ^ (d j * n' j + d j * n j) := by
    rw [hc, hc', ← pow_mul, ← pow_mul, ← pow_add]
  have h2 : ∏ e ∈ Finset.univ.filter (fun e => tgt e = j), c (src e) ^ r e =
      2 ^ (∑ e ∈ Finset.univ.filter (fun e => tgt e = j), m e * n (src e)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    calc c (src e) ^ r e = ((2 ^ d (src e)) ^ n (src e)) ^ r e := by rw [hc]
      _ = ((2 ^ d (src e)) ^ r e) ^ n (src e) := pow_right_comm _ _ _
      _ = (2 ^ m e) ^ n (src e) := by rw [← hr e]
      _ = 2 ^ (m e * n (src e)) := by rw [← pow_mul]
  exact Nat.pow_right_injective (le_refl 2) (h1.symm.trans (h.trans h2))

end cards

section spec
open P6Species
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
variable {t : B → ℝ}

/-- sinks = targets of the arrows. -/
theorem onRay_col_card_true (S : Spec B (Arrow χ)) (ha : P6PROJECTIVE.Arrows χ S)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (c c' : B → ℕ) (r : Arrow χ → ℕ)
    (hc : ∀ i, c i = (2 ^ S.d i) ^ n i) (hc' : ∀ i, c' i = (2 ^ S.d i) ^ n' i)
    (hr : ∀ a, 2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.src a)) ^ r a)
    (hsrc : ∀ j, χ.colour j = false → n' j = n j)
    (hsink : ∀ j, χ.colour j = true →
      c' j * c j = ∏ e ∈ Finset.univ.filter (fun e => S.tgt e = j), c (S.src e) ^ r e) :
    P6RAY.OnRay t (col χ true x) u n' := by
  refine onRay_col_true χ ht hs he hn hsrc (fun j hj => ?_)
  have h1 := exponent_of_card S.src S.tgt (fun a => Module.finrank k (K (S.m a))) r S.d c c' n n' hc hc' hr j
    (hsink j hj)
  have h3 : S.d j * n' j + S.d j * n j = ∑ a : Arrow χ,
      if a.val.2 = j then max (S.d a.val.1) (S.d a.val.2) * n a.val.1 else 0 := by
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    obtain ⟨e1, e2, -, -, e5⟩ := ha a
    rw [e5, e1, e2]
  have h4 := congrArg (fun z : ℕ => (z : ℤ)) h3
  push_cast at h4 ⊢
  exact h4

/-- sinks = sources of the arrows. -/
theorem onRay_col_card_false (S : Spec B (Arrow χ)) (ha : P6PROJECTIVE.Arrows χ S)
    (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * G (α i) (α j))
    {x : B →₀ ℝ} {u : ℝ} {n n' : B → ℕ} (hn : P6RAY.OnRay t x u n)
    (c c' : B → ℕ) (r : Arrow χ → ℕ)
    (hc : ∀ i, c i = (2 ^ S.d i) ^ n i) (hc' : ∀ i, c' i = (2 ^ S.d i) ^ n' i)
    (hr : ∀ a, 2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.tgt a)) ^ r a)
    (hsrc : ∀ j, χ.colour j = true → n' j = n j)
    (hsink : ∀ j, χ.colour j = false →
      c' j * c j = ∏ e ∈ Finset.univ.filter (fun e => S.src e = j), c (S.tgt e) ^ r e) :
    P6RAY.OnRay t (col χ false x) u n' := by
  refine onRay_col_false χ ht hs he hn hsrc (fun j hj => ?_)
  have h1 := exponent_of_card S.tgt S.src (fun a => Module.finrank k (K (S.m a))) r S.d c c' n n' hc hc' hr j
    (hsink j hj)
  have h3 : S.d j * n' j + S.d j * n j = ∑ a : Arrow χ,
      if a.val.1 = j then max (S.d a.val.1) (S.d a.val.2) * n a.val.2 else 0 := by
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    obtain ⟨e1, e2, -, -, e5⟩ := ha a
    rw [e5, e1, e2]
  have h4 := congrArg (fun z : ℕ => (z : ℤ)) h3
  push_cast at h4 ⊢
  exact h4

end spec
end FAMROOTS

namespace FAMIN

section nodepow
variable {B : Type} [Fintype B] [DecidableEq B] {FD : B → Type} [∀ i, Field (FD i)] {A : Type} [CommRing A]
  {lam rho : (∀ i, FD i) →+* A} {X : Type} [AddCommGroup X]

/-- The vertex part of a finite action at `i` is a vector space over the vertex field at `i`: its size is a power of
the size of that field. -/
theorem card_node_pow [∀ i, Finite (FD i)] [Finite X] (α : Act lam rho X) (i : B) :
    ∃ n : ℕ, Nat.card (α.node (Pi.single i 1)) = Nat.card (FD i) ^ n := by
  have hmem : ∀ (c : FD i) (x : X), α.d (Pi.single i c) x ∈ α.node (Pi.single i 1) := by
    intro c x
    show α.d (Pi.single i 1) (α.d (Pi.single i c) x) = α.d (Pi.single i c) x
    rw [← α.d_mul, ← Pi.single_mul, one_mul]
  letI : Module (FD i) (α.node (Pi.single i 1)) :=
    { smul := fun c x => ⟨α.d (Pi.single i c) x.1, hmem c x.1⟩
      one_smul := fun x => Subtype.ext (show α.d (Pi.single i 1) x.1 = x.1 from x.2)
      mul_smul := fun c c' x => Subtype.ext (by
        show α.d (Pi.single i (c * c')) x.1 = α.d (Pi.single i c) (α.d (Pi.single i c') x.1)
        rw [Pi.single_mul, α.d_mul])
      smul_zero := fun c => Subtype.ext (show α.d (Pi.single i c) 0 = 0 from α.d_zero _)
      smul_add := fun c x y => Subtype.ext
        (show α.d (Pi.single i c) (x.1 + y.1) = α.d (Pi.single i c) x.1 + α.d (Pi.single i c) y.1 from α.d_add _ _ _)
      add_smul := fun c c' x => Subtype.ext (by
        show α.d (Pi.single i (c + c')) x.1 = α.d (Pi.single i c) x.1 + α.d (Pi.single i c') x.1
        rw [Pi.single_add, α.d_addl])
      zero_smul := fun x => Subtype.ext (by
        show α.d (Pi.single i 0) x.1 = 0
        rw [Pi.single_zero, α.d_zerol]) }
  haveI : Fintype (FD i) := Fintype.ofFinite _
  haveI : Fintype (α.node (Pi.single i 1)) := Fintype.ofFinite _
  refine ⟨Module.finrank (FD i) (α.node (Pi.single i 1)), ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

theorem one_lt_card_field [∀ i, Finite (FD i)] (i : B) : 1 < Nat.card (FD i) := by
  haveI : Fintype (FD i) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- The exponents of a size vector over the vertex fields. -/
noncomputable def lg (FD : B → Type) [∀ i, Field (FD i)] (c : B → ℕ) : B → ℕ :=
  fun i => Nat.log (Nat.card (FD i)) (c i)

/-- The size of the vertex part at `i` of a finite action is the size of the vertex field to its exponent. -/
theorem cnt_pow [∀ i, Finite (FD i)] [Finite X] (α : Act lam rho X) (i : B) :
    cnt α i = Nat.card (FD i) ^ lg FD (cnt α) i := by
  obtain ⟨n, hn⟩ := card_node_pow α i
  show Nat.card (α.node (Pi.single i 1)) =
    Nat.card (FD i) ^ Nat.log (Nat.card (FD i)) (Nat.card (α.node (Pi.single i 1)))
  rw [hn, Nat.log_pow (one_lt_card_field i)]

/-- The exponent vector of the simple action at `j` is the indicator of `j`. -/
theorem lg_simple [∀ i, Finite (FD i)] (lam rho : (∀ i, FD i) →+* A) (j : B) :
    lg FD (cnt (simpleAct lam rho j)) = Pi.single j 1 := by
  funext i
  show Nat.log (Nat.card (FD i)) (Nat.card ((simpleAct lam rho j).node (Pi.single i 1))) = (Pi.single j 1 : B → ℕ) i
  by_cases h : i = j
  · subst h
    have htop : (simpleAct lam rho i).node (Pi.single i 1) = ⊤ := by
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      show (Pi.single i (1 : FD i) : ∀ i, FD i) i * x = x
      rw [Pi.single_eq_same, one_mul]
    rw [htop, AddSubgroup.card_top, Pi.single_eq_same]
    have h1 := Nat.log_pow (one_lt_card_field (FD := FD) i) 1
    rwa [pow_one] at h1
  · have hbot : (simpleAct lam rho j).node (Pi.single i 1) = ⊥ := by
      ext x
      simp only [AddSubgroup.mem_bot]
      show (Pi.single i (1 : FD i) : ∀ i, FD i) j * x = x ↔ x = 0
      rw [Pi.single_eq_of_ne (Ne.symm h), zero_mul]
      exact ⟨fun hx => hx.symm, fun hx => hx.symm⟩
    rw [hbot, AddSubgroup.card_bot, Nat.log_one_right, Pi.single_eq_of_ne h]

/-- An indecomposable finite action has a vertex part with a nonzero exponent. -/
theorem lg_ne_zero [∀ i, Finite (FD i)] [Finite X] (α : Act lam rho X) (hi : Indec α) :
    ∃ i, lg FD (cnt α) i ≠ 0 := by
  by_contra hall
  have hall' : ∀ i, lg FD (cnt α) i = 0 := fun i => by
    by_contra h
    exact hall ⟨i, h⟩
  obtain ⟨x, hx⟩ := hi.1
  apply hx
  have hz : ∀ i, α.d (Pi.single i 1) x = 0 := by
    intro i
    have hc : Nat.card (α.node (Pi.single i 1)) = 1 := by
      have h := cnt_pow α i
      rw [hall' i, pow_zero] at h
      exact h
    have hsub : Subsingleton (α.node (Pi.single i 1)) := (Nat.card_eq_one_iff_unique.mp hc).1
    have hm : α.d (Pi.single i 1) x ∈ α.node (Pi.single i 1) := by
      show α.d (Pi.single i 1) (α.d (Pi.single i 1) x) = α.d (Pi.single i 1) x
      rw [← α.d_mul, ← Pi.single_mul, one_mul]
    exact congrArg Subtype.val (Subsingleton.elim (⟨_, hm⟩ : α.node (Pi.single i 1)) 0)
  have hsum : (∑ i, Pi.single i (1 : FD i) : ∀ i, FD i) = 1 := Finset.univ_sum_single (1 : ∀ i, FD i)
  have h2 : α.d (∑ i, Pi.single i (1 : FD i)) x = ∑ i, α.d (Pi.single i 1) x :=
    map_sum (α.dHomL x) (fun i => (Pi.single i (1 : FD i) : ∀ i, FD i)) Finset.univ
  calc x = α.d 1 x := (α.d_one x).symm
    _ = α.d (∑ i, Pi.single i (1 : FD i)) x := by rw [hsum]
    _ = ∑ i, α.d (Pi.single i 1) x := h2
    _ = 0 := Finset.sum_eq_zero (fun i _ => hz i)

end nodepow
end FAMIN

namespace FAMASM
open P6Species FAMIN

section fields

theorem card_K (n : ℕ) (h : n ≠ 0) : Nat.card (K n) = 2 ^ n := by
  have h1 := GaloisField.card 2 n h
  simpa [Nat.card_eq_fintype_card] using h1

theorem card_K_fin (n : ℕ) : Nat.card (K n) = 2 ^ Module.finrank k (K n) := by
  haveI : Fintype (K n) := Fintype.ofFinite _
  have h := Module.card_eq_pow_finrank (K := k) (V := K n)
  rw [Nat.card_eq_fintype_card, h, ZMod.card]

end fields

/-- The adapter of the stopping predicates: -/
theorem stops_adapter {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) :
    ∀ (n : ℕ) (b : Bool) (z : B →₀ ℝ), (∀ i, 0 ≤ z i) → FAMROOTS.Stops χ b z (n + 1) →
      FAMIN.Stops (P6P34.Alternating.col χ) (fun z : B →₀ ℝ => ∀ i, 0 ≤ z i) n b z
  | 0, b, z, hz, h => by
    rcases (FAMROOTS.stops_succ χ).mp h with ⟨i, hi⟩ | h'
    · exact absurd (hz i) (not_le.mpr hi)
    · obtain ⟨i, hi⟩ := (FAMROOTS.stops_zero χ).mp h'
      show ¬ ∀ i, 0 ≤ P6P34.Alternating.col χ b z i
      exact fun hall => absurd (hall i) (not_le.mpr hi)
  | n + 1, b, z, hz, h => by
    rcases (FAMROOTS.stops_succ χ).mp h with ⟨i, hi⟩ | h'
    · exact absurd (hz i) (not_le.mpr hi)
    · by_cases hG : ∀ i, 0 ≤ P6P34.Alternating.col χ b z i
      · exact Or.inr (stops_adapter χ n (!b) (P6P34.Alternating.col χ b z) hG h')
      · exact Or.inl hG

end FAMASM

namespace FAMASM
open P6Species FAMIN F16 P6P34.Alternating Classical

section spec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (S : Spec B (Arrow χ))

/-- the source-side map of a Spec, edge by edge. -/
theorem right_apply (c : S.D) (e : Arrow χ) :
    S.rightMap.toRingHom c e = (S.atSrc e).toRingHom (c (S.src e)) := rfl

/-- the target-side map of a Spec, edge by edge. -/
theorem left_apply (c : S.D) (e : Arrow χ) :
    S.leftMap.toRingHom c e = (S.atTgt e).toRingHom (c (S.tgt e)) := rfl

/-- the source-side degree of an arrow. -/
noncomputable def rs (a : Arrow χ) : ℕ := Nat.log (Nat.card (K (S.d (S.src a)))) (Nat.card (K (S.m a)))

/-- the target-side degree of an arrow. -/
noncomputable def rt (a : Arrow χ) : ℕ := Nat.log (Nat.card (K (S.d (S.tgt a)))) (Nat.card (K (S.m a)))

theorem card_rs (a : Arrow χ) : Nat.card (K (S.m a)) = Nat.card (K (S.d (S.src a))) ^ rs χ S a := by
  letI : Algebra (K (S.d (S.src a))) (K (S.m a)) := (S.atSrc a).toRingHom.toAlgebra
  haveI : Fintype (K (S.d (S.src a))) := Fintype.ofFinite _
  haveI : Fintype (K (S.m a)) := Fintype.ofFinite _
  have h : Nat.card (K (S.m a)) =
      Nat.card (K (S.d (S.src a))) ^ Module.finrank (K (S.d (S.src a))) (K (S.m a)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  have h1 : 1 < Nat.card (K (S.d (S.src a))) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  show Nat.card (K (S.m a)) =
    Nat.card (K (S.d (S.src a))) ^ Nat.log (Nat.card (K (S.d (S.src a)))) (Nat.card (K (S.m a)))
  rw [h, Nat.log_pow h1]

theorem card_rt (a : Arrow χ) : Nat.card (K (S.m a)) = Nat.card (K (S.d (S.tgt a))) ^ rt χ S a := by
  letI : Algebra (K (S.d (S.tgt a))) (K (S.m a)) := (S.atTgt a).toRingHom.toAlgebra
  haveI : Fintype (K (S.d (S.tgt a))) := Fintype.ofFinite _
  haveI : Fintype (K (S.m a)) := Fintype.ofFinite _
  have h : Nat.card (K (S.m a)) =
      Nat.card (K (S.d (S.tgt a))) ^ Module.finrank (K (S.d (S.tgt a))) (K (S.m a)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  have h1 : 1 < Nat.card (K (S.d (S.tgt a))) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  show Nat.card (K (S.m a)) =
    Nat.card (K (S.d (S.tgt a))) ^ Nat.log (Nat.card (K (S.d (S.tgt a)))) (Nat.card (K (S.m a)))
  rw [h, Nat.log_pow h1]

variable {t : B → ℝ}

theorem d_ne (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ)) (i : B) : S.d i ≠ 0 := by
  intro h0
  have h1 := hs i
  rw [h0, Nat.cast_zero] at h1
  exact (pow_pos (ht i) 2).ne' h1

theorem pow_rs (hd : ∀ i, S.d i ≠ 0) (a : Arrow χ) :
    2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.src a)) ^ rs χ S a := by
  rw [← card_K_fin (S.m a), ← card_K (S.d (S.src a)) (hd _)]
  exact card_rs χ S a

theorem pow_rt (hd : ∀ i, S.d i ≠ 0) (a : Arrow χ) :
    2 ^ Module.finrank k (K (S.m a)) = (2 ^ S.d (S.tgt a)) ^ rt χ S a := by
  rw [← card_K_fin (S.m a), ← card_K (S.d (S.tgt a)) (hd _)]
  exact card_rt χ S a

/-- The scaled vector of a size vector: the coordinate at `i` is `t i` times the exponent of the size over the vertex
field at `i`. -/
noncomputable def vec (t : B → ℝ) (c : B → ℕ) : B →₀ ℝ := FAMROOTS.zvec t (lg (fun i => K (S.d i)) c)

/-- the scaled vector of the sink reflection of a finite action of the onto
class is the colour reflection (colour true) of its scaled vector. -/
theorem refl_true (ha : P6PROJECTIVE.Arrows χ S) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (β : Bip S.leftMap.toRingHom S.rightMap.toRingHom) (δ : Dual S.rightMap.toRingHom)
    (hsink : ∀ i, χ.colour i = true → β.w i = 0) (hsource : ∀ i, χ.colour i = false → β.w i = 1)
    (X : Type) [AddCommGroup X] [Finite X] (α : Act S.leftMap.toRingHom S.rightMap.toRingHom X)
    (h : Onto β δ α) :
    vec χ S t (cnt (plusAct β δ α)) = col χ true (vec χ S t (cnt α)) := by
  haveI : Finite (Plus β δ α) := finite_plus β δ α
  have hd := d_ne χ S ht hs
  have hq : ∀ i, Nat.card (K (S.d i)) = 2 ^ S.d i := fun i => card_K _ (hd i)
  have hc : ∀ i, cnt α i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt α) i := fun i => by
    rw [← hq i]
    exact cnt_pow α i
  have hc' : ∀ i, cnt (plusAct β δ α) i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) i :=
    fun i => by
      rw [← hq i]
      exact cnt_pow (plusAct β δ α) i
  have hsrc : ∀ j, χ.colour j = false →
      lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) j = lg (fun i => K (S.d i)) (cnt α) j := by
    intro j hj
    have hw : (Pi.single j 1 : S.D) * β.w = Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Pi.mul_apply, Pi.single_eq_same, hsource i hj, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hij, zero_mul]
    show Nat.log (Nat.card (K (S.d j))) (Nat.card ((plusAct β δ α).node (Pi.single j 1))) =
      Nat.log (Nat.card (K (S.d j))) (Nat.card (α.node (Pi.single j 1)))
    rw [card_plus_source β δ α (Pi.single j 1) hw]
  have hsk : ∀ j, χ.colour j = true →
      cnt (plusAct β δ α) j * cnt α j =
        ∏ e ∈ Finset.univ.filter (fun e => S.tgt e = j), cnt α (S.src e) ^ rs χ S e := by
    intro j hj
    exact card_plus_sink_pi (fun i => K (S.d i)) (fun e => K (S.m e)) S.src S.tgt
      (fun e => (S.atSrc e).toRingHom) (fun e => (S.atTgt e).toRingHom) S.leftMap.toRingHom S.rightMap.toRingHom
      (fun _ _ => rfl) (fun _ _ => rfl) (rs χ S) (card_rs χ S) β δ α h j (hsink j hj)
  have h1 := FAMROOTS.onRay_col_card_true χ S ha ht hs he
    (FAMROOTS.onRay_zvec (t := t) (lg (fun i => K (S.d i)) (cnt α)))
    (cnt α) (cnt (plusAct β δ α)) (rs χ S) hc hc' (pow_rs χ S hd) hsrc hsk
  exact FAMROOTS.onRay_unique one_ne_zero (FAMROOTS.onRay_zvec _) h1

/-- the same for the reversed species and the colour false. -/
theorem refl_false (ha : P6PROJECTIVE.Arrows χ S) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (β : Bip S.rightMap.toRingHom S.leftMap.toRingHom) (δ : Dual S.leftMap.toRingHom)
    (hsink : ∀ i, χ.colour i = false → β.w i = 0) (hsource : ∀ i, χ.colour i = true → β.w i = 1)
    (X : Type) [AddCommGroup X] [Finite X] (α : Act S.rightMap.toRingHom S.leftMap.toRingHom X)
    (h : Onto β δ α) :
    vec χ S t (cnt (plusAct β δ α)) = col χ false (vec χ S t (cnt α)) := by
  haveI : Finite (Plus β δ α) := finite_plus β δ α
  have hd := d_ne χ S ht hs
  have hq : ∀ i, Nat.card (K (S.d i)) = 2 ^ S.d i := fun i => card_K _ (hd i)
  have hc : ∀ i, cnt α i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt α) i := fun i => by
    rw [← hq i]
    exact cnt_pow α i
  have hc' : ∀ i, cnt (plusAct β δ α) i = (2 ^ S.d i) ^ lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) i :=
    fun i => by
      rw [← hq i]
      exact cnt_pow (plusAct β δ α) i
  have hsrc : ∀ j, χ.colour j = true →
      lg (fun i => K (S.d i)) (cnt (plusAct β δ α)) j = lg (fun i => K (S.d i)) (cnt α) j := by
    intro j hj
    have hw : (Pi.single j 1 : S.D) * β.w = Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Pi.mul_apply, Pi.single_eq_same, hsource i hj, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hij, zero_mul]
    show Nat.log (Nat.card (K (S.d j))) (Nat.card ((plusAct β δ α).node (Pi.single j 1))) =
      Nat.log (Nat.card (K (S.d j))) (Nat.card (α.node (Pi.single j 1)))
    rw [card_plus_source β δ α (Pi.single j 1) hw]
  have hsk : ∀ j, χ.colour j = false →
      cnt (plusAct β δ α) j * cnt α j =
        ∏ e ∈ Finset.univ.filter (fun e => S.src e = j), cnt α (S.tgt e) ^ rt χ S e := by
    intro j hj
    exact card_plus_sink_pi (fun i => K (S.d i)) (fun e => K (S.m e)) S.tgt S.src
      (fun e => (S.atTgt e).toRingHom) (fun e => (S.atSrc e).toRingHom) S.rightMap.toRingHom S.leftMap.toRingHom
      (fun _ _ => rfl) (fun _ _ => rfl) (rt χ S) (card_rt χ S) β δ α h j (hsink j hj)
  have h1 := FAMROOTS.onRay_col_card_false χ S ha ht hs he
    (FAMROOTS.onRay_zvec (t := t) (lg (fun i => K (S.d i)) (cnt α)))
    (cnt α) (cnt (plusAct β δ α)) (rt χ S) hc hc' (pow_rt χ S hd) hsrc hsk
  exact FAMROOTS.onRay_unique one_ne_zero (FAMROOTS.onRay_zvec _) h1

/-- The species of a Spec whose arrows run from the colour false to the colour true. -/
noncomputable abbrev sys0 (ha : P6PROJECTIVE.Arrows χ S) : Sys (fun i => K (S.d i)) S.A :=
  FAMINB.sysOf S χ.colour (fun e => (ha e).2.2.1) (fun e => (ha e).2.2.2.1)

/-- the instance of the root interface for the species of a bicoloured Spec. -/
noncomputable def rootsOf (ha : P6PROJECTIVE.Arrows χ S) (ht : ∀ i, 0 < t i) (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    Roots (sys0 χ S ha) (B →₀ ℝ) where
  vec := vec χ S t
  R := col χ
  G := fun z => ∀ i, 0 ≤ z i
  Φ := F16.positiveRoots cs
  Ψ := F16.roots cs
  σ := F16.simpleRoot
  τ := t
  colr := χ.colour
  τ_pos := ht
  G_vec := fun n => FAMROOTS.zvec_nonneg ht _
  G_smul := by
    intro c v hc hv i
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le (hv i)
  R_R := fun b v => col_col χ b v
  R_smul := fun b c v => FAMROOTS.col_smul χ b c v
  refl := by
    intro b X _ α hf ho
    haveI := hf
    cases b
    · exact refl_false χ S ha ht hs he _ _
        (fun i hi => by
          show (1 : K (S.d i)) - (if χ.colour i = false then 1 else 0) = 0
          rw [if_pos hi, sub_self])
        (fun i hi => by
          show (1 : K (S.d i)) - (if χ.colour i = false then 1 else 0) = 1
          rw [if_neg (by rw [hi]; decide), sub_zero]) X α ho
    · exact refl_true χ S ha ht hs he _ _
        (fun i hi => by
          show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 0
          rw [if_neg (by rw [hi]; decide)])
        (fun i hi => by
          show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 1
          rw [if_pos hi]) X α ho
  stop := by
    intro b v hG hne
    exact ⟨2 * orderOf (χ.prod true * χ.prod false), stops_adapter χ _ b v hG
      (FAMROOTS.Stops.mono χ (FAMROOTS.stops_of_nonneg χ b hne hG) (Nat.le_succ _))⟩
  vec_ne := by
    intro X _ α hf hi
    haveI := hf
    obtain ⟨i, hi'⟩ := lg_ne_zero α hi
    exact FAMROOTS.zvec_ne_zero ht hi'
  Φ_ne := fun x hx => F16.Glue.root_ne_zero cs hx.1
  Φ_G := fun x hx => hx.2
  step := by
    intro b x hx
    by_cases h : ∃ i, χ.colour i = b ∧ x = F16.simpleRoot i
    · exact Or.inl h
    · exact Or.inr (FAMROOTS.col_pos χ b hx (fun i hi hxi => h ⟨i, hi, hxi⟩))
  R_σ := fun i => FAMROOTS.col_simple χ rfl
  neg_σ := by
    intro i c hc hG
    have h := hG i
    rw [Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have h1 : (F16.simpleRoot i : B →₀ ℝ) i = 1 := by simp [F16.simpleRoot]
    rw [h1] at h
    linarith
  σ_inj := by
    intro i i' c hc h
    by_contra hne
    have h1 := DFunLike.congr_fun h i'
    rw [Finsupp.smul_apply, smul_eq_mul] at h1
    have a1 : (F16.simpleRoot i' : B →₀ ℝ) i' = 1 := by simp [F16.simpleRoot]
    have a2 : (F16.simpleRoot i : B →₀ ℝ) i' = 0 := by simp [F16.simpleRoot, Finsupp.single_apply, hne]
    rw [a1, a2, mul_zero] at h1
    exact one_ne_zero h1
  σ_Ψ := fun i => F16.Glue.simpleRoot_mem_roots cs i
  R_Ψ := fun b x hx => FAMROOTS.col_root χ b hx
  pos := by
    intro x hx c hc hG
    refine FAMROOTS.pos_of_nonneg hx (fun i => ?_)
    have h := hG i
    rw [Finsupp.smul_apply, smul_eq_mul] at h
    by_contra hneg
    exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg hc (not_le.mp hneg)))
  simple := by
    intro lam rho j
    show FAMROOTS.zvec t (lg (fun i => K (S.d i)) (cnt (simpleAct lam rho j))) = t j • F16.simpleRoot j
    rw [lg_simple]
    exact FAMROOTS.zvec_single j
  sink := by
    intro i hi
    show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 0
    rw [if_neg (by rw [hi]; decide)]
  source := by
    intro i hi
    show (if χ.colour i = false then (1 : K (S.d i)) else 0) = 1
    rw [if_pos hi]

end spec
end FAMASM

namespace FAMASM
open P6Species FAMIN F16 P6P34.Alternating Classical

section assembly
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
  (S : Spec B (Arrow χ))

/-- A member of a class of the species of `S` whose scaled vector is the scale at its end vertex times `x`. -/
structure Mem (ha : P6PROJECTIVE.Arrows χ S) (t : B → ℝ) (x : B →₀ ℝ) where
  j : B
  r : ℕ
  X : Type
  [grp : AddCommGroup X]
  α : Act S.leftMap.toRingHom S.rightMap.toRingHom X
  cls : Cls j r (sys0 χ S ha) X α
  hv : vec χ S t (cnt α) = t j • x

attribute [instance] Mem.grp

/-- Every positive root is realized by a member of a class (from `Roots.realize` for the instance `rootsOf`). -/
theorem exists_mem (ha : P6PROJECTIVE.Arrows χ S) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j))
    (x : B →₀ ℝ) (hx : x ∈ F16.positiveRoots cs) : Nonempty (Mem χ S ha t x) := by
  haveI : IsSemisimpleRing (∀ i, K (S.d i)) := FAMINB.semisimpleD S
  obtain ⟨j, r, X, inst, α, hc, hv⟩ := (rootsOf χ S ha ht hs he).realize x hx
  exact ⟨{ j := j, r := r, X := X, grp := inst, α := α, cls := hc, hv := hv }⟩

theorem family (ha : P6PROJECTIVE.Arrows χ S) {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hs : ∀ i, t i ^ 2 = (S.d i : ℝ))
    (he : ∀ i j, ((P6SCALE.euler χ S.d i j + P6SCALE.euler χ S.d j i : ℤ) : ℝ) =
      2 * t i * t j * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) :
    Nonempty (P6FAMILY.Family (cs := cs) S t) := by
  haveI : IsSemisimpleRing (∀ i, K (S.d i)) := FAMINB.semisimpleD S
  have hq1 : ∀ i, 1 < Nat.card (K (S.d i)) := fun i => one_lt_card_field (FD := fun i => K (S.d i)) i
  let m : ∀ x : {x // x ∈ F16.positiveRoots cs}, Mem χ S ha t x.1 :=
    fun x => Classical.choice (exists_mem χ S ha ht hs he x.1 x.2)
  have hcov : ∀ X : ModuleCat.{0} S.H, Module.Finite S.H X → P6HLAY.IndecMod X →
      ∃ x, Nonempty (X ≅ FAMINB.objOf S (m x).α) := by
    intro X hfin hind
    haveI : Finite S.H := Module.finite_of_finite k
    haveI : Finite X := Module.finite_of_finite S.H
    have hi := FAMINB.indec_of_indecMod S X hind
    obtain ⟨x, hx, j, r, hcls, hv⟩ :=
      (rootsOf χ S ha ht hs he).classify X (FAMINB.actOf S X) inferInstance hi
    refine ⟨⟨x, hx⟩, ?_⟩
    have hiso : Iso (FAMINB.actOf S X) (m ⟨x, hx⟩).α :=
      (rootsOf χ S ha ht hs he).iso_of_vec x j (m ⟨x, hx⟩).j r (m ⟨x, hx⟩).r X (FAMINB.actOf S X)
        (m ⟨x, hx⟩).X (m ⟨x, hx⟩).α hcls (m ⟨x, hx⟩).cls hv (m ⟨x, hx⟩).hv
    exact FAMINB.iso_objOf S X (m ⟨x, hx⟩).α hiso
  have hray : ∀ x : {x // x ∈ F16.positiveRoots cs},
      ∃ u : ℝ, 0 < u ∧ P6RAY.OnRay t x.val u (S.dimv (FAMINB.objOf S (m x).α)) := by
    intro x
    haveI : Finite (m x).X := Cls.finite (m x).j (m x).r (sys0 χ S ha) (m x).X (m x).α (m x).cls
    have h2 : lg (fun i => K (S.d i)) (cnt (m x).α) = S.dimv (FAMINB.objOf S (m x).α) := by
      funext v
      show Nat.log (Nat.card (K (S.d v))) (Nat.card ((m x).α.node (Pi.single v 1))) = _
      rw [FAMINB.card_node S (m x).α v, Nat.log_pow (hq1 v)]
    have h1 : FAMROOTS.zvec t (lg (fun i => K (S.d i)) (cnt (m x).α)) = t (m x).j • x.1 := (m x).hv
    rw [h2] at h1
    refine ⟨t (m x).j, ht _, fun i => ?_⟩
    have h3 := DFunLike.congr_fun h1 i
    rw [FAMROOTS.zvec_apply, Finsupp.smul_apply, smul_eq_mul] at h3
    exact h3
  exact ⟨{
    obj := fun x => FAMINB.objOf S (m x).α
    finite := fun x => (FAMINB.cls_fields S χ.colour _ _ (m x).j (m x).r (m x).α (m x).cls).1
    indec := fun x => (FAMINB.cls_fields S χ.colour _ _ (m x).j (m x).r (m x).α (m x).cls).2.1
    rigid := fun x => (FAMINB.cls_fields S χ.colour _ _ (m x).j (m x).r (m x).α (m x).cls).2.2
    covers := hcov
    ray := hray }⟩

end assembly

/-- The statement of the open named input:
Used hypotheses: `0 < t`, `t ^ 2 = d`, `Arrows χ S` and the Euler-form equation; the others are not used. -/
theorem familyInput : P6BUILD.FamilyInput := by
  intro B W _ _ M _ _ cs _ _ _ χ S t _ ht hs ha he _ _
  exact family χ S ha ht hs he

end FAMASM

namespace P6HERDFULL

open F1 F16 P6V P6HLAY P6P34.Alternating P6Species P6PROJECTIVE P6RAY P6FAMILY

theorem herd_iff : P6HLAY.HERD ↔
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M → IsCryst M → ∀ χ : Bicolouring cs, Nonempty (HerdModel χ) :=
  Iff.rfl

/-- The model of the hereditary layer exists for every finite irreducible crystallographic Coxeter system and every
bicolouring, with no hypothesis: -/
theorem herdFull : P6HLAY.HERD :=
  P6HERDALL.unitProof_P6HERDALL.1 FAMASM.familyInput

end P6HERDFULL
