/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1c63r
public import Library.Steps.P1c63rf
public import Library.Steps.Latfu
public import Library.Steps.P1hochk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1MINRES

open MvPolynomial P5P81K P1KOSZ

/-- A graded free resolution of the face ring `K[Δ]` over `S = K[x_v : v ∈ V]`, written by matrices: `F_i` is free on the
finite set `B i`, the basis vector `e_b` of degree `deg i b` (so `F_i = ⊕_b S(-deg i b)`); the differential `F_{i+1} → F_i`
sends `e_b` to `∑_{b'} D i b b' e_{b'}` with `D i b b'` homogeneous of degree `deg (i+1) b - deg i b'` (zero when that is
negative); the augmentation `F_0 → K[Δ]` sends `e_b` to the class of `g b`, homogeneous of degree `deg 0 b`. -/
structure GrFreeRes (K : Type) [Field K] (V : Type) (Δ : Finset (Finset V)) where
  B : ℕ → Type
  fin : ∀ i, Fintype (B i)
  deg : ∀ i, B i → ℕ
  D : ∀ i, B (i + 1) → B i → MvPolynomial V K
  g : B 0 → MvPolynomial V K
  D_hom : ∀ i b b', (D i b b').IsHomogeneous (deg (i + 1) b - deg i b') ∧ (deg (i + 1) b < deg i b' → D i b b' = 0)
  g_hom : ∀ b, (g b).IsHomogeneous (deg 0 b)

namespace GrFreeRes

variable {K : Type} [Field K] {V : Type} {Δ : Finset (Finset V)}

instance instFin (F : GrFreeRes K V Δ) (i : ℕ) : Fintype (F.B i) := F.fin i

/-- The differential `F_{i+1} → F_i` on coefficient vectors. -/
noncomputable def dmap (F : GrFreeRes K V Δ) (i : ℕ) (f : F.B (i + 1) → MvPolynomial V K) : F.B i → MvPolynomial V K :=
  fun b' => ∑ b, F.D i b b' * f b

/-- The augmentation `F_0 → K[Δ]`. -/
noncomputable def aug (F : GrFreeRes K V Δ) (f : F.B 0 → MvPolynomial V K) : FaceRing K Δ :=
  cls K Δ (∑ b, f b * F.g b)

/-- `F` is a resolution: `⋯ → F_1 → F_0 → K[Δ] → 0` is exact. -/
def IsResolution (F : GrFreeRes K V Δ) : Prop :=
  Function.Surjective F.aug ∧ (∀ f, F.aug f = 0 ↔ ∃ h, F.dmap 0 h = f) ∧
    ∀ i f, F.dmap i f = 0 ↔ ∃ h, F.dmap (i + 1) h = f

/-- `F` is minimal: every matrix entry lies in the ideal of the variables (`d(F) ⊆ 𝔪F`). -/
def Minimal (F : GrFreeRes K V Δ) : Prop :=
  ∀ i b b', constantCoeff (F.D i b b') = 0

/-- The number of basis vectors of `F_i` of degree `j`: the multiplicity of `S(-j)` in `F_i`. -/
def genCount (F : GrFreeRes K V Δ) (i j : ℕ) : ℕ :=
  Fintype.card {b : F.B i // F.deg i b = j}

/-- `(F_i ⊗_S K)_j`: the basis vectors of `F_i` of degree `j`. -/
abbrev torChain (F : GrFreeRes K V Δ) (i j : ℕ) : Type := {b : F.B i // F.deg i b = j} → K

/-- The differential of `F ⊗_S K` in degree `j` (the constant terms of the matrix). -/
noncomputable def dK (F : GrFreeRes K V Δ) (i j : ℕ) : F.torChain (i + 1) j →ₗ[K] F.torChain i j where
  toFun f b' := ∑ b, constantCoeff (F.D i b.1 b'.1) * f b
  map_add' f g := by funext b'; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext b'; simp [Finset.mul_sum, mul_left_comm]

/-- `dim_K Tor_i^S(K[Δ], K)_j` computed from `F`: the homology of `F ⊗_S K` in degree `j`. -/
noncomputable def torBetti (F : GrFreeRes K V Δ) : ℕ → ℕ → ℕ
  | 0, j => Module.finrank K (F.torChain 0 j ⧸ LinearMap.range (F.dK 0 j))
  | i + 1, j => Module.finrank K (↥(LinearMap.ker (F.dK i j)) ⧸
      (LinearMap.range (F.dK (i + 1) j)).comap (LinearMap.ker (F.dK i j)).subtype)

end GrFreeRes

/-- **The resolution sentence** (Bruns-Herzog 1.5.5 with 1.6.5): the graded Betti numbers of a minimal graded free
resolution of `K[Δ]` are the Koszul Betti numbers: `F_i` has exactly `kBetti K Δ i j` basis vectors of degree `j`. -/
def MINRES : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V))
    (F : GrFreeRes K V Δ), F.IsResolution → F.Minimal → ∀ i j : ℕ, F.genCount i j = kBetti K Δ i j

/-- Minimality alone: for a minimal resolution the homology of `F ⊗_S K` is `F ⊗_S K` (Bruns-Herzog 1.5.5 (b)). -/
def TORMIN : Prop :=
  ∀ (K : Type) [Field K] (V : Type) (Δ : Finset (Finset V)) (F : GrFreeRes K V Δ),
    F.Minimal → ∀ i j : ℕ, F.torBetti i j = F.genCount i j

open F1 F16 FUSS P1OF P1C63R

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- The last module of every minimal graded free resolution of `K[Σ]` over the polynomial ring in the `N` vertex
variables is `S(-N)^β`, `β = dim H~_{n-1}(Σ; K) ≥ 1`: `F_i = 0` for `i > N - n`, every basis vector of `F_{N-n}` has
degree `N`, and there are `β` of them. -/
def LASTRES {V : Type} [LinearOrder V] (K : Type) [Field K] (Dl : Finset (Finset V)) (n : ℕ) : Prop :=
  ∀ F : GrFreeRes K ↥(vtxSet Dl) (onVtx Dl), F.IsResolution → F.Minimal →
    n ≤ (vtxSet Dl).card ∧
    (∀ i : ℕ, (vtxSet Dl).card < i + n → IsEmpty (F.B i)) ∧
    (∀ b : F.B ((vtxSet Dl).card - n), F.deg _ b = (vtxSet Dl).card) ∧
    Fintype.card (F.B ((vtxSet Dl).card - n)) = Module.finrank K (P1C75F.homologyK K Dl ((n : ℤ) - 1)) ∧
    1 ≤ Module.finrank K (P1C75F.homologyK K Dl ((n : ℤ) - 1))

open Classical in
/-- **The earlier paper on shellings, Corollary 6.3 (3), the resolution sentence**, both parking complexes of every finite Coxeter group. -/
def C63MIN : Prop :=
  ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      LASTRES K (P1T51B.cpfPos cs χ m) (Fintype.card B) ∧ LASTRES K (cpfL cs χ m) (Fintype.card B)

/-- **Existence**: every face ring has a minimal graded free resolution. -/
def EXIST : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V)),
    ∃ F : GrFreeRes K V Δ, F.IsResolution ∧ F.Minimal

def UNIT_P1MINRES : Prop := MINRES ∧ C63MIN ∧ TORMIN ∧ EXIST

end P1MINRES

namespace P1MINRES

open MvPolynomial P5P81K P1KOSZ

namespace GrFreeRes

variable {K : Type} [Field K] {V : Type} {Δ : Finset (Finset V)}

theorem dK_eq_zero (F : GrFreeRes K V Δ) (hF : F.Minimal) (i j : ℕ) : F.dK i j = 0 := by
  ext f b'
  simp only [dK, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero (fun b _ => by rw [hF i b.1 b'.1, zero_mul])

theorem finrank_torChain (F : GrFreeRes K V Δ) (i j : ℕ) :
    Module.finrank K (F.torChain i j) = F.genCount i j := by
  simp [torChain, genCount, Module.finrank_fintype_fun_eq_card]

theorem torBetti_of_minimal (F : GrFreeRes K V Δ) (hF : F.Minimal) (i j : ℕ) :
    F.torBetti i j = F.genCount i j := by
  cases i with
  | zero =>
    have h : LinearMap.range (F.dK 0 j) = ⊥ := by rw [F.dK_eq_zero hF, LinearMap.range_zero]
    show Module.finrank K (F.torChain 0 j ⧸ LinearMap.range (F.dK 0 j)) = _
    rw [(Submodule.quotEquivOfEqBot _ h).finrank_eq, finrank_torChain]
  | succ i =>
    have hk : LinearMap.ker (F.dK i j) = ⊤ := by rw [F.dK_eq_zero hF, LinearMap.ker_zero]
    have hr : (LinearMap.range (F.dK (i + 1) j)).comap (LinearMap.ker (F.dK i j)).subtype = ⊥ := by
      rw [F.dK_eq_zero hF (i + 1), LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
    show Module.finrank K (↥(LinearMap.ker (F.dK i j)) ⧸
      (LinearMap.range (F.dK (i + 1) j)).comap (LinearMap.ker (F.dK i j)).subtype) = _
    rw [(Submodule.quotEquivOfEqBot _ hr).finrank_eq, (LinearEquiv.ofTop _ hk).finrank_eq, finrank_torChain]

theorem isEmpty_of_genCount (F : GrFreeRes K V Δ) (i : ℕ) (h : ∀ j, F.genCount i j = 0) : IsEmpty (F.B i) := by
  refine ⟨fun b => ?_⟩
  have h1 := h (F.deg i b)
  rw [genCount, Fintype.card_eq_zero_iff] at h1
  exact h1.false ⟨b, rfl⟩

theorem deg_of_genCount (F : GrFreeRes K V Δ) (i N : ℕ) (h : ∀ j, j ≠ N → F.genCount i j = 0) (b : F.B i) :
    F.deg i b = N := by
  by_contra hne
  have h1 := h (F.deg i b) hne
  rw [genCount, Fintype.card_eq_zero_iff] at h1
  exact h1.false ⟨b, rfl⟩

theorem card_of_genCount (F : GrFreeRes K V Δ) (i N : ℕ) (h : ∀ b : F.B i, F.deg i b = N) :
    Fintype.card (F.B i) = F.genCount i N := by
  rw [genCount]
  exact (Fintype.card_congr ⟨fun b => ⟨b, h b⟩, fun b => b.1, fun _ => rfl, fun _ => rfl⟩)

end GrFreeRes

theorem tormin : TORMIN := fun _ _ _ _ F hF i j => F.torBetti_of_minimal hF i j

open F1 F16 FUSS P1OF P1C63R

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
theorem lastres_of_lastmod (hMR : MINRES) {V : Type} [LinearOrder V] (K : Type) [Field K]
    (Dl : Finset (Finset V)) (n : ℕ) (hL : LASTMOD K Dl n) : LASTRES K Dl n := by
  intro F hR hM
  obtain ⟨hn, h1, h2, h3⟩ := hL
  have hc : ∀ i j, F.genCount i j = kBetti K (onVtx Dl) i j := hMR K _ (onVtx Dl) F hR hM
  have he : (vtxSet Dl).card - n + n = (vtxSet Dl).card := Nat.sub_add_cancel hn
  have hdeg : ∀ b : F.B ((vtxSet Dl).card - n), F.deg _ b = (vtxSet Dl).card :=
    F.deg_of_genCount _ _ (fun j hj => by rw [hc]; exact h2 _ j he hj)
  refine ⟨hn, fun i hi => F.isEmpty_of_genCount i (fun j => by rw [hc]; exact h1 i j hi), hdeg, ?_, (h3 _ he).2⟩
  rw [F.card_of_genCount _ _ hdeg, hc]
  exact (h3 _ he).1

open Classical in
theorem c63min_of_minres (hMR : MINRES) : C63MIN := by
  intro K _ B W _ _ M _ _ cs χ m hm
  exact ⟨lastres_of_lastmod hMR K _ _ ((P1HOCHK.c63r K B W M cs χ m hm).1),
    lastres_of_lastmod hMR K _ _ (P1HOCHK.c63rf K B W M cs χ m hm)⟩

end P1MINRES

namespace P1MINRES
namespace Asm

universe u

variable (K : Type) [Field K]

/-- The data: `C p q` with horizontal `h : C (p+1) q → C p q` and vertical `v : C p (q+1) → C p q`, the row augmentation
`α q : C 0 q → A q` onto the complex `(A, dA)`, and the column augmentation `γ p : C p 0 → G p`. -/
structure DC where
  C : ℕ → ℕ → Type
  A : ℕ → Type
  G : ℕ → Type
  [instCg : ∀ p q, AddCommGroup (C p q)]
  [instCm : ∀ p q, Module K (C p q)]
  [instAg : ∀ q, AddCommGroup (A q)]
  [instAm : ∀ q, Module K (A q)]
  [instGg : ∀ p, AddCommGroup (G p)]
  [instGm : ∀ p, Module K (G p)]
  h : ∀ p q, C (p + 1) q →ₗ[K] C p q
  v : ∀ p q, C p (q + 1) →ₗ[K] C p q
  α : ∀ q, C 0 q →ₗ[K] A q
  dA : ∀ q, A (q + 1) →ₗ[K] A q
  γ : ∀ p, C p 0 →ₗ[K] G p

attribute [instance] DC.instCg DC.instCm DC.instAg DC.instAm DC.instGg DC.instGm

variable {K}

/-- The axioms: commuting squares, compatible augmentations, `γ ∘ h = 0`, exact augmented rows and columns. -/
structure DC.Good (D : DC K) : Prop where
  comm : ∀ p q x, D.h p q (D.v (p + 1) q x) = D.v p q (D.h p (q + 1) x)
  av : ∀ q x, D.α q (D.v 0 q x) = D.dA q (D.α (q + 1) x)
  gh : ∀ p x, D.γ p (D.h p 0 x) = 0
  asurj : ∀ q, Function.Surjective (D.α q)
  akr : ∀ q, LinearMap.ker (D.α q) = LinearMap.range (D.h 0 q)
  hkr : ∀ p q, LinearMap.ker (D.h p q) = LinearMap.range (D.h (p + 1) q)
  gsurj : ∀ p, Function.Surjective (D.γ p)
  gkr : ∀ p, LinearMap.ker (D.γ p) = LinearMap.range (D.v p 0)
  vkr : ∀ p q, LinearMap.ker (D.v p q) = LinearMap.range (D.v p (q + 1))

/-- The cycles of `A` in degree `n` (everything in degree 0). -/
def DC.Z (D : DC K) : ∀ n, Submodule K (D.A n)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (D.dA m)

/-- The homology of `A` in degree `n`. -/
abbrev DC.H (D : DC K) (n : ℕ) : Type :=
  ↥(D.Z n) ⧸ (LinearMap.range (D.dA n)).comap (D.Z n).subtype

namespace DC

variable (D : DC K)

theorem mem_Z_succ (m : ℕ) (x : D.A (m + 1)) : x ∈ D.Z (m + 1) ↔ D.dA m x = 0 := Iff.rfl

theorem mem_Z_zero (x : D.A 0) : x ∈ D.Z 0 := Submodule.mem_top

variable {D}

theorem Good.vv (hD : D.Good) (p q : ℕ) (x : D.C p (q + 2)) : D.v p q (D.v p (q + 1) x) = 0 := by
  have : D.v p (q + 1) x ∈ LinearMap.ker (D.v p q) := by rw [hD.vkr]; exact ⟨x, rfl⟩
  exact this

theorem Good.ah (hD : D.Good) (q : ℕ) (x : D.C 1 q) : D.α q (D.h 0 q x) = 0 := by
  have : D.h 0 q x ∈ LinearMap.ker (D.α q) := by rw [hD.akr]; exact ⟨x, rfl⟩
  exact this

theorem Good.gv (hD : D.Good) (p : ℕ) (x : D.C p 1) : D.γ p (D.v p 0 x) = 0 := by
  have : D.v p 0 x ∈ LinearMap.ker (D.γ p) := by rw [hD.gkr]; exact ⟨x, rfl⟩
  exact this

/-- The vertical map on the first column maps the image of `h` into itself. -/
theorem Good.v_range (hD : D.Good) (q : ℕ) (x : D.C 0 (q + 1)) (hx : x ∈ LinearMap.range (D.h 0 (q + 1))) :
    D.v 0 q x ∈ LinearMap.range (D.h 0 q) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨D.v 1 q y, hD.comm 0 q y⟩

/-- The shifted data: drop the first column; the new row augmentation is `h` onto its image. -/
noncomputable def shift (D : DC K) (hD : D.Good) : DC K where
  C p q := D.C (p + 1) q
  A q := ↥(LinearMap.range (D.h 0 q))
  G p := D.G (p + 1)
  instCg p q := D.instCg (p + 1) q
  instCm p q := D.instCm (p + 1) q
  instAg q := inferInstance
  instAm q := inferInstance
  instGg p := D.instGg (p + 1)
  instGm p := D.instGm (p + 1)
  h p q := D.h (p + 1) q
  v p q := D.v (p + 1) q
  α q := (D.h 0 q).rangeRestrict
  dA q := (D.v 0 q).restrict (fun x hx => hD.v_range q x hx)
  γ p := D.γ (p + 1)

theorem shift_good (hD : D.Good) : (D.shift hD).Good where
  comm p q x := hD.comm (p + 1) q x
  av q x := Subtype.ext (hD.comm 0 q x)
  gh p x := hD.gh (p + 1) x
  asurj q := show Function.Surjective (D.h 0 q).rangeRestrict from LinearMap.surjective_rangeRestrict _
  akr q := by
    show LinearMap.ker (D.h 0 q).rangeRestrict = LinearMap.range (D.h 1 q)
    rw [LinearMap.ker_rangeRestrict, hD.hkr]
  hkr p q := hD.hkr (p + 1) q
  gsurj p := hD.gsurj (p + 1)
  gkr p := hD.gkr (p + 1)
  vkr p q := hD.vkr (p + 1) q

/-- Degree 0: `H_0(A) ≅ G_0`. -/
theorem base (hD : D.Good) : Nonempty (D.H 0 ≃ₗ[K] D.G 0) := by
  let ψ : D.C 0 0 →ₗ[K] D.H 0 :=
    ((LinearMap.range (D.dA 0)).comap (D.Z 0).subtype).mkQ ∘ₗ (D.α 0).codRestrict (D.Z 0) (fun x => D.mem_Z_zero _)
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, rfl⟩ := hD.asurj 0 a
    exact ⟨c, rfl⟩
  have hk : LinearMap.ker ψ = LinearMap.ker (D.γ 0) := by
    ext x
    simp only [LinearMap.mem_ker, ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.codRestrict_apply,
      LinearMap.mem_range]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, rfl⟩ := hD.asurj 1 a
      rw [← hD.av] at ha
      have h1 : x - D.v 0 0 y ∈ LinearMap.ker (D.α 0) := by
        rw [LinearMap.mem_ker, map_sub, ha, sub_self]
      rw [hD.akr] at h1
      obtain ⟨z, hz⟩ := h1
      have : x = D.v 0 0 y + D.h 0 0 z := by rw [hz]; abel
      rw [this, map_add, hD.gv, hD.gh, add_zero]
    · intro hx
      have h1 : x ∈ LinearMap.ker (D.γ 0) := hx
      rw [hD.gkr] at h1
      obtain ⟨y, rfl⟩ := h1
      exact ⟨D.α 1 y, (hD.av 0 y).symm⟩
  exact ⟨(LinearMap.quotKerEquivOfSurjective ψ hψ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective (D.γ 0) (hD.gsurj 0)⟩

/-- The shift: `H_{n+1}(A) ≅ H_n(A')`. -/
theorem step (hD : D.Good) (n : ℕ) : Nonempty (D.H (n + 1) ≃ₗ[K] (D.shift hD).H n) := by
  let P : Submodule K (D.C 0 (n + 1)) := LinearMap.ker (D.α n ∘ₗ D.v 0 n)
  have hP : ∀ c : P, D.α n (D.v 0 n c.1) = 0 := fun c => c.2
  -- first map: c ↦ [α c]
  let f1 : P →ₗ[K] ↥(D.Z (n + 1)) :=
    (D.α (n + 1) ∘ₗ P.subtype).codRestrict (D.Z (n + 1)) (fun c => by
      show D.dA n (D.α (n + 1) c.1) = 0
      rw [← hD.av]; exact hP c)
  let φ1 : P →ₗ[K] D.H (n + 1) := ((LinearMap.range (D.dA (n + 1))).comap (D.Z (n + 1)).subtype).mkQ ∘ₗ f1
  -- second map: c ↦ [v c]
  have hvc : ∀ c : P, D.v 0 n c.1 ∈ LinearMap.range (D.h 0 n) := fun c => by
    rw [← hD.akr]; exact hP c
  let f2a : P →ₗ[K] (D.shift hD).A n := (D.v 0 n ∘ₗ P.subtype).codRestrict _ hvc
  have hf2 : ∀ c : P, f2a c ∈ (D.shift hD).Z n := by
    intro c
    cases n with
    | zero => exact Submodule.mem_top
    | succ m =>
      show (D.shift hD).dA m (f2a c) = 0
      exact Subtype.ext (hD.vv 0 m c.1)
  let f2 : P →ₗ[K] ↥((D.shift hD).Z n) := f2a.codRestrict _ hf2
  let φ2 : P →ₗ[K] (D.shift hD).H n :=
    ((LinearMap.range ((D.shift hD).dA n)).comap ((D.shift hD).Z n).subtype).mkQ ∘ₗ f2
  have s1 : Function.Surjective φ1 := by
    intro y
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, rfl⟩ := hD.asurj (n + 1) a
    have hc : c ∈ P := by
      show D.α n (D.v 0 n c) = 0
      rw [hD.av]; exact ha
    exact ⟨⟨c, hc⟩, rfl⟩
  have s2 : Function.Surjective φ2 := by
    intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hzr : z.1 ∈ LinearMap.range (D.v 0 n) := by
      cases n with
      | zero =>
        rw [← hD.gkr]
        obtain ⟨w, hw⟩ := z.2
        show D.γ 0 z.1 = 0
        rw [← hw]; exact hD.gh 0 w
      | succ m =>
        rw [← hD.vkr]
        have := congrArg Subtype.val hz
        exact this
    obtain ⟨c, hc⟩ := hzr
    have hcP : c ∈ P := by
      show D.α n (D.v 0 n c) = 0
      rw [hc]
      have : z.1 ∈ LinearMap.ker (D.α n) := by rw [hD.akr]; exact z.2
      exact this
    refine ⟨⟨c, hcP⟩, ?_⟩
    show Submodule.Quotient.mk (f2 ⟨c, hcP⟩) = Submodule.Quotient.mk ⟨z, hz⟩
    congr 1
    exact Subtype.ext (Subtype.ext hc)
  have hk : LinearMap.ker φ1 = LinearMap.ker φ2 := by
    ext c
    simp only [LinearMap.mem_ker, φ1, φ2, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, rfl⟩ := hD.asurj (n + 2) a
      have ha' : D.α (n + 1) c.1 = D.α (n + 1) (D.v 0 (n + 1) y) := by rw [hD.av]; exact ha.symm
      have h1 : c.1 - D.v 0 (n + 1) y ∈ LinearMap.ker (D.α (n + 1)) := by
        rw [LinearMap.mem_ker, map_sub, ha', sub_self]
      rw [hD.akr] at h1
      obtain ⟨z, hz⟩ := h1
      refine ⟨⟨D.h 0 (n + 1) z, z, rfl⟩, Subtype.ext ?_⟩
      show D.v 0 n (D.h 0 (n + 1) z) = D.v 0 n c.1
      rw [hz, map_sub, hD.vv, sub_zero]
    · rintro ⟨⟨w, z, rfl⟩, hw⟩
      have hw' : D.v 0 n (D.h 0 (n + 1) z) = D.v 0 n c.1 := congrArg Subtype.val hw
      have h1 : c.1 - D.h 0 (n + 1) z ∈ LinearMap.ker (D.v 0 n) := by
        rw [LinearMap.mem_ker, map_sub, hw', sub_self]
      rw [hD.vkr] at h1
      obtain ⟨y, hy⟩ := h1
      refine ⟨D.α (n + 2) y, ?_⟩
      show D.dA (n + 1) (D.α (n + 2) y) = D.α (n + 1) c.1
      rw [← hD.av, hy, map_sub, hD.ah, sub_zero]
  exact ⟨(LinearMap.quotKerEquivOfSurjective φ1 s1).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective φ2 s2⟩

/-- **The assembly lemma**: `H_n(A) ≅ G_n` for every `n`. -/
theorem assembly : ∀ (n : ℕ) (D : DC K), D.Good → Nonempty (D.H n ≃ₗ[K] D.G n)
  | 0, D, hD => base hD
  | n + 1, D, hD => ⟨(step hD n).some ≪≫ₗ (assembly n (D.shift hD) (shift_good hD)).some⟩

end DC
end Asm
end P1MINRES

namespace P1MINRES
namespace Inst

open MvPolynomial P5P81K P1KOSZ

section Helpers

variable {K : Type} [Field K] {V : Type}

/-- The homogeneous polynomials of degree `j - e` (zero when `e > j`). -/
noncomputable def pc (K V : Type) [Field K] (j e : ℕ) : Submodule K (MvPolynomial V K) :=
  if e ≤ j then homogeneousSubmodule V K (j - e) else ⊥

theorem mem_pc {j e : ℕ} {x : MvPolynomial V K} :
    x ∈ pc K V j e ↔ (e ≤ j → x.IsHomogeneous (j - e)) ∧ (j < e → x = 0) := by
  unfold pc
  split_ifs with h
  · rw [mem_homogeneousSubmodule]
    exact ⟨fun hx => ⟨fun _ => hx, fun h' => absurd h (by omega)⟩, fun hx => hx.1 h⟩
  · rw [Submodule.mem_bot]
    exact ⟨fun hx => ⟨fun h' => absurd h' h, fun _ => hx⟩, fun hx => hx.2 (by omega)⟩

theorem pc_zero_of_lt {j e : ℕ} {x : MvPolynomial V K} (hx : x ∈ pc K V j e) (h : j < e) : x = 0 :=
  (mem_pc.1 hx).2 h

theorem pc_hom {j e : ℕ} {x : MvPolynomial V K} (hx : x ∈ pc K V j e) (h : e ≤ j) : x.IsHomogeneous (j - e) :=
  (mem_pc.1 hx).1 h

theorem mem_pc_of_hom {j e : ℕ} {x : MvPolynomial V K} (h : e ≤ j) (hx : x.IsHomogeneous (j - e)) :
    x ∈ pc K V j e := mem_pc.2 ⟨fun _ => hx, fun h' => absurd h (by omega)⟩

theorem hc_mul_hom {a b : MvPolynomial V K} {i : ℕ} (ha : a.IsHomogeneous i) (n : ℕ) :
    homogeneousComponent n (a * b) = if i ≤ n then a * homogeneousComponent (n - i) b else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent b, Finset.mul_sum, map_sum]
  have hterm : ∀ k, homogeneousComponent n (a * homogeneousComponent k b) =
      if n = i + k then a * homogeneousComponent k b else 0 := fun k =>
    homogeneousComponent_of_mem (ha.mul (homogeneousComponent_isHomogeneous k b))
  simp only [hterm]
  split_ifs with h
  · have hk : ∀ k, (if n = i + k then a * homogeneousComponent k b else 0) =
        if k = n - i then a * homogeneousComponent k b else 0 := fun k => by
      split_ifs <;> first | rfl | (exfalso; omega)
    simp only [hk]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [Finset.mem_range, not_lt] at hm
      rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
  · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)

end Helpers

section FaceGrading

variable {K : Type} [Field K] {V : Type}

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem faceIdeal_hc (Δ : Finset (Finset V)) {p : MvPolynomial V K} (hp : p ∈ faceIdeal K Δ) (n : ℕ) :
    homogeneousComponent n p ∈ faceIdeal K Δ := by
  have hI : (faceIdeal K Δ).IsHomogeneous (homogeneousSubmodule V K) := by
    apply Ideal.homogeneous_span
    rintro x ⟨s, -, rfl⟩
    exact ⟨s.degree, isHomogeneous_monomial _ rfl⟩
  exact homogeneousComponent_mem_of_mem hI hp n

theorem cls_hc_of_piece (Δ : Finset (Finset V)) {p : MvPolynomial V K} {n : ℕ} (hy : cls K Δ p ∈ piece K Δ n) :
    cls K Δ (homogeneousComponent n p) = cls K Δ p := by
  obtain ⟨r, hr, hrp⟩ := Submodule.mem_map.1 hy
  have hrp' : cls K Δ r = cls K Δ p := hrp
  have h1 : p - r ∈ faceIdeal K Δ := by
    rw [← Ideal.Quotient.eq]; exact hrp'.symm
  have h2 := faceIdeal_hc Δ h1 n
  rw [map_sub, homogeneousComponent_eq_self hr] at h2
  rw [← hrp']
  exact Ideal.Quotient.eq.2 h2

end FaceGrading

section KoszulS

variable (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The `q`-element vertex sets. -/
abbrev KS (q : ℕ) : Type := {T : Finset V // T.card = q}

/-- The Koszul differential of the polynomial ring `S` itself. -/
noncomputable def kdS (q : ℕ) : (KS V (q + 1) → MvPolynomial V K) →ₗ[K] (KS V q → MvPolynomial V K) where
  toFun f T := ∑ w : V, if h : w ∉ T.1 then
      (-1 : MvPolynomial V K) ^ (T.1.filter (· < w)).card * X w *
        f ⟨insert w T.1, by rw [Finset.card_insert_of_notMem h, T.2]⟩ else 0
  map_add' f g := by
    funext T
    simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  map_smul' c f := by
    funext T
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · simp
    · exact mul_smul_comm c _ _

/-- The Koszul chains of `S` of internal degree `d`. -/
noncomputable def gradedS (q d : ℕ) : Submodule K (KS V q → MvPolynomial V K) :=
  Submodule.pi Set.univ (fun _ => pc K V d q)

end KoszulS

/-- The Koszul complex of the variables over `S` is a complex, exact in positive homological degree and, in homological
degree 0, has homology `K` in internal degree 0 only (internal degree by internal degree). -/
def KACYC : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V],
    (∀ q (f : KS V (q + 2) → MvPolynomial V K), kdS K V q (kdS K V (q + 1) f) = 0) ∧
    (∀ d, 0 < d → ∀ p : MvPolynomial V K, p.IsHomogeneous d → ∃ g ∈ gradedS K V 1 d, kdS K V 0 g = fun _ => p) ∧
    ∀ d q (f : KS V (q + 1) → MvPolynomial V K), f ∈ gradedS K V (q + 1) d → kdS K V q f = 0 →
      ∃ g ∈ gradedS K V (q + 2) d, kdS K V (q + 1) g = f

section DCRes

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {Δ : Finset (Finset V)}
variable (F : GrFreeRes K V Δ) (j : ℕ)

/-- The degree-`j` part of `K_q(x; F_p)`. -/
noncomputable def Csub (p q : ℕ) : Submodule K (KS V q → F.B p → MvPolynomial V K) :=
  Submodule.pi Set.univ (fun _ => Submodule.pi Set.univ (fun b => pc K V j (q + F.deg p b)))

theorem mem_Csub {p q : ℕ} {x : KS V q → F.B p → MvPolynomial V K} :
    x ∈ Csub F j p q ↔ ∀ T b, x T b ∈ pc K V j (q + F.deg p b) := by
  simp [Csub, Submodule.mem_pi]

/-- The horizontal map: the differential of `F`. -/
noncomputable def hL (p q : ℕ) :
    (KS V q → F.B (p + 1) → MvPolynomial V K) →ₗ[K] (KS V q → F.B p → MvPolynomial V K) where
  toFun f T := F.dmap p (f T)
  map_add' f g := by funext T b'; simp [GrFreeRes.dmap, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext T b'; simp [GrFreeRes.dmap, Finset.smul_sum, mul_smul_comm]

/-- The vertical map: the Koszul differential, entry by entry. -/
noncomputable def vL (p q : ℕ) :
    (KS V (q + 1) → F.B p → MvPolynomial V K) →ₗ[K] (KS V q → F.B p → MvPolynomial V K) where
  toFun f T b := kdS K V q (fun T' => f T' b) T
  map_add' f g := by
    funext T b
    exact congrFun ((kdS K V q).map_add (fun T' => f T' b) (fun T' => g T' b)) T
  map_smul' c f := by
    funext T b
    exact congrFun ((kdS K V q).map_smul c (fun T' => f T' b)) T

/-- The row augmentation: the augmentation of `F`, entry by entry. -/
noncomputable def αL (q : ℕ) : (KS V q → F.B 0 → MvPolynomial V K) →ₗ[K] KChain K Δ q where
  toFun f T := F.aug (f T)
  map_add' f g := by funext T; simp [GrFreeRes.aug, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by funext T; simp [GrFreeRes.aug, Finset.smul_sum, smul_mul_assoc]

/-- The column augmentation: the constant terms of the degree-`j` basis coordinates. -/
noncomputable def γL (p : ℕ) :
    (KS V 0 → F.B p → MvPolynomial V K) →ₗ[K] ({b : F.B p // F.deg p b = j} → K) where
  toFun f b := constantCoeff (f ⟨∅, Finset.card_empty⟩ b.1)
  map_add' f g := by funext b; simp
  map_smul' c f := by funext b; simp

theorem term_mem {p q : ℕ} (b : F.B (p + 1)) (b' : F.B p) {y : MvPolynomial V K}
    (hy : y ∈ pc K V j (q + F.deg (p + 1) b)) : F.D p b b' * y ∈ pc K V j (q + F.deg p b') := by
  obtain ⟨hD1, hD2⟩ := F.D_hom p b b'
  by_cases hlt : F.deg (p + 1) b < F.deg p b'
  · rw [hD2 hlt, zero_mul]; exact Submodule.zero_mem _
  by_cases hle : q + F.deg (p + 1) b ≤ j
  · apply mem_pc_of_hom (by omega)
    have e : j - (q + F.deg p b') = (F.deg (p + 1) b - F.deg p b') + (j - (q + F.deg (p + 1) b)) := by omega
    rw [e]; exact hD1.mul (pc_hom hy hle)
  · rw [pc_zero_of_lt hy (by omega), mul_zero]; exact Submodule.zero_mem _

theorem hL_mem (p q : ℕ) (x) (hx : x ∈ Csub F j (p + 1) q) : hL F p q x ∈ Csub F j p q := by
  rw [mem_Csub] at hx ⊢
  intro T b'
  exact Submodule.sum_mem _ fun b _ => term_mem F j b b' (hx T b)

theorem vterm_mem {e : ℕ} (c : ℕ) (w : V) {y : MvPolynomial V K} (hy : y ∈ pc K V j (e + 1)) :
    (-1 : MvPolynomial V K) ^ c * X w * y ∈ pc K V j e := by
  by_cases hle : e + 1 ≤ j
  · apply mem_pc_of_hom (by omega)
    have hX : (X w : MvPolynomial V K).IsHomogeneous 1 := by apply isHomogeneous_X
    have hm : ((-1 : MvPolynomial V K) ^ c).IsHomogeneous (0 * c) := (show ((1 : MvPolynomial V K)).IsHomogeneous 0 by apply isHomogeneous_one).neg.pow c
    have e1 : j - e = 0 * c + 1 + (j - (e + 1)) := by omega
    rw [e1]; exact (hm.mul hX).mul (pc_hom hy hle)
  · rw [pc_zero_of_lt hy (by omega), mul_zero]; exact Submodule.zero_mem _

theorem vL_mem (p q : ℕ) (x) (hx : x ∈ Csub F j p (q + 1)) : vL F p q x ∈ Csub F j p q := by
  rw [mem_Csub] at hx ⊢
  intro T b
  have h1 : ∀ T' : KS V (q + 1), x T' b ∈ pc K V j (q + F.deg p b + 1) := fun T' => by
    have := hx T' b; rwa [show q + 1 + F.deg p b = q + F.deg p b + 1 by omega] at this
  show kdS K V q (fun T' => x T' b) T ∈ _
  simp only [kdS, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun w _ => ?_
  split_ifs with hw <;> first | exact Submodule.zero_mem _ | exact vterm_mem j _ w (h1 _)

theorem αL_mem (q : ℕ) (x) (hx : x ∈ Csub F j 0 q) : αL F q x ∈ gradedChain K Δ q j := by
  rw [mem_Csub] at hx
  unfold gradedChain
  split_ifs with hq
  · rw [Submodule.mem_pi]; intro T _
    show cls K Δ (∑ b, x T b * F.g b) ∈ piece K Δ (j - q)
    unfold piece
    refine Submodule.mem_map_of_mem (Submodule.sum_mem _ fun b _ => ?_)
    by_cases hle : q + F.deg 0 b ≤ j
    · have e1 : j - q = (j - (q + F.deg 0 b)) + F.deg 0 b := by omega
      rw [mem_homogeneousSubmodule, e1]; exact (pc_hom (hx T b) hle).mul (F.g_hom b)
    · rw [pc_zero_of_lt (hx T b) (by omega), zero_mul]; exact Submodule.zero_mem _
  · rw [Submodule.mem_bot]; funext T
    show cls K Δ (∑ b, x T b * F.g b) = 0
    rw [Finset.sum_eq_zero fun b _ => by rw [pc_zero_of_lt (hx T b) (by omega), zero_mul], map_zero]

/-- The degree-`j` double complex `F ⊗ K(x; S)` with its two augmentations. -/
noncomputable def dc : Asm.DC K where
  C p q := ↥(Csub F j p q)
  A q := ↥(gradedChain K Δ q j)
  G p := {b : F.B p // F.deg p b = j} → K
  h p q := (hL F p q).restrict (fun x hx => hL_mem F j p q x hx)
  v p q := (vL F p q).restrict (fun x hx => vL_mem F j p q x hx)
  α q := (αL F q).restrict (fun x hx => αL_mem F j q x hx)
  dA q := (Dk K Δ q).restrict (fun x hx => HXP1KOSZOAux.differential_mem_gradedChain q j x hx)
  γ p := γL F j p ∘ₗ (Csub F j p 0).subtype

end DCRes

end Inst
end P1MINRES

namespace P1MINRES
namespace Inst

open MvPolynomial P5P81K P1KOSZ

section Good

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {Δ : Finset (Finset V)}
variable (F : GrFreeRes K V Δ) (j : ℕ)

theorem pc_shift {a e : ℕ} {x : MvPolynomial V K} (hx : x ∈ pc K V (j - a) e) (he : 1 ≤ e) :
    x ∈ pc K V j (e + a) := by
  rw [mem_pc] at hx ⊢
  refine ⟨fun h => ?_, fun h => hx.2 (by omega)⟩
  rw [show j - (e + a) = j - a - e by omega]; exact hx.1 (by omega)

theorem pc_unshift {a e : ℕ} {x : MvPolynomial V K} (hx : x ∈ pc K V j (e + a)) (he : 1 ≤ e) :
    x ∈ pc K V (j - a) e := by
  rw [mem_pc] at hx ⊢
  refine ⟨fun h => ?_, fun h => hx.2 (by omega)⟩
  rw [show j - a - e = j - (e + a) by omega]; exact hx.1 (by omega)

/-- The degree-`e` part of a vector of `F_i`. -/
noncomputable def πF (i e : ℕ) (f : F.B i → MvPolynomial V K) : F.B i → MvPolynomial V K :=
  fun b => if F.deg i b ≤ e then homogeneousComponent (e - F.deg i b) (f b) else 0

theorem dmap_proj (i e : ℕ) (f : F.B (i + 1) → MvPolynomial V K) :
    F.dmap i (πF F (i + 1) e f) = πF F i e (F.dmap i f) := by
  funext b'
  simp only [GrFreeRes.dmap, πF]
  by_cases hb' : F.deg i b' ≤ e
  · rw [if_pos hb', map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨hD1, hD2⟩ := F.D_hom i b b'
    by_cases hlt : F.deg (i + 1) b < F.deg i b'
    · rw [hD2 hlt]; simp
    rw [hc_mul_hom hD1]
    by_cases hbe : F.deg (i + 1) b ≤ e
    · rw [if_pos hbe, if_pos (by omega),
        show e - F.deg i b' - (F.deg (i + 1) b - F.deg i b') = e - F.deg (i + 1) b by omega]
    · rw [if_neg hbe, if_neg (by omega), mul_zero]
  · rw [if_neg hb']
    refine Finset.sum_eq_zero fun b _ => ?_
    obtain ⟨hD1, hD2⟩ := F.D_hom i b b'
    by_cases hlt : F.deg (i + 1) b < F.deg i b'
    · rw [hD2 hlt, zero_mul]
    · rw [if_neg (by omega), mul_zero]

theorem aug_proj (e : ℕ) (f : F.B 0 → MvPolynomial V K) :
    ∑ b, πF F 0 e f b * F.g b = homogeneousComponent e (∑ b, f b * F.g b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (f b), hc_mul_hom (F.g_hom b), πF]
  split_ifs <;> ring

theorem proj_mem {i q : ℕ} (hq : q ≤ j) (f : F.B i → MvPolynomial V K) (b : F.B i) :
    πF F i (j - q) f b ∈ pc K V j (q + F.deg i b) := by
  unfold πF
  split_ifs with h
  · apply mem_pc_of_hom (by omega)
    rw [show j - (q + F.deg i b) = j - q - F.deg i b by omega]
    exact homogeneousComponent_isHomogeneous _ _
  · exact Submodule.zero_mem _

theorem proj_self {i q : ℕ} (hq : q ≤ j) (f : F.B i → MvPolynomial V K) (hf : ∀ b, f b ∈ pc K V j (q + F.deg i b)) :
    πF F i (j - q) f = f := by
  funext b
  unfold πF
  split_ifs with h
  · rw [show j - q - F.deg i b = j - (q + F.deg i b) by omega]
    exact homogeneousComponent_eq_self (pc_hom (hf b) (by omega))
  · exact (pc_zero_of_lt (hf b) (by omega)).symm

theorem zero_of_lt {i q : ℕ} (hq : j < q) (f : F.B i → MvPolynomial V K) (hf : ∀ b, f b ∈ pc K V j (q + F.deg i b)) :
    f = 0 := by
  funext b; exact pc_zero_of_lt (hf b) (by omega)

end Good

section GoodFields

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {Δ : Finset (Finset V)}
variable (F : GrFreeRes K V Δ) (j : ℕ)

theorem dc_comm (p q : ℕ) (x : (dc F j).C (p + 1) (q + 1)) :
    (dc F j).h p q ((dc F j).v (p + 1) q x) = (dc F j).v p q ((dc F j).h p (q + 1) x) := by
  apply Subtype.ext
  funext T b'
  show F.dmap p (fun b => kdS K V q (fun T' => x.1 T' b) T) b' = kdS K V q (fun T' => F.dmap p (x.1 T') b') T
  simp only [GrFreeRes.dmap, kdS, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases em (w ∈ T.1) with hw | hw
  · simp [hw]
  · simp only [hw, not_false_eq_true, dite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

theorem dc_av (q : ℕ) (x : (dc F j).C 0 (q + 1)) :
    (dc F j).α q ((dc F j).v 0 q x) = (dc F j).dA q ((dc F j).α (q + 1) x) := by
  apply Subtype.ext
  funext T
  show F.aug (fun b => kdS K V q (fun T' => x.1 T' b) T) = Dk K Δ q (fun T' => F.aug (x.1 T')) T
  simp only [GrFreeRes.aug, kdS, Dk, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases em (w ∈ T.1) with hw | hw
  · simp [hw]
  · simp only [hw, not_false_eq_true, dite_true, Finset.mul_sum, map_mul, map_pow, map_neg, map_one]
    exact Finset.sum_congr rfl fun b _ => by ring

theorem dc_gh (hM : F.Minimal) (p : ℕ) (x : (dc F j).C (p + 1) 0) : (dc F j).γ p ((dc F j).h p 0 x) = 0 := by
  funext b
  show constantCoeff (F.dmap p (x.1 ⟨∅, Finset.card_empty⟩) b.1) = 0
  simp only [GrFreeRes.dmap, map_sum, map_mul]
  exact Finset.sum_eq_zero fun c _ => by rw [hM p c b.1, zero_mul]

theorem dc_asurj (hR : F.IsResolution) (q : ℕ) : Function.Surjective ((dc F j).α q) := by
  intro y
  by_cases hq : q ≤ j
  · have hy : ∀ T, y.1 T ∈ piece K Δ (j - q) := by
      have := y.2
      simp only [gradedChain, if_pos hq, Submodule.mem_pi] at this
      exact fun T => this T (Set.mem_univ _)
    choose f hf using fun T => hR.1 (y.1 T)
    refine ⟨⟨fun T => πF F 0 (j - q) (f T), (mem_Csub F j).2 fun T b => proj_mem F j hq _ b⟩, ?_⟩
    apply Subtype.ext
    funext T
    show cls K Δ (∑ b, πF F 0 (j - q) (f T) b * F.g b) = y.1 T
    rw [aug_proj, cls_hc_of_piece]
    · exact hf T
    · have : cls K Δ (∑ b, f T b * F.g b) = y.1 T := hf T
      rw [this]; exact hy T
  · refine ⟨0, ?_⟩
    have h0 : y = 0 := by
      have := y.2
      simp only [gradedChain, if_neg hq, Submodule.mem_bot] at this
      exact Subtype.ext this
    rw [h0, map_zero]

theorem dc_akr (hR : F.IsResolution) (q : ℕ) :
    LinearMap.ker ((dc F j).α q) = LinearMap.range ((dc F j).h 0 q) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hT : ∀ T, F.aug (x.1 T) = 0 := fun T => congrFun (congrArg Subtype.val hx) T
    have hxm := (mem_Csub F j).1 x.2
    by_cases hq : q ≤ j
    · choose H hH using fun T => (hR.2.1 (x.1 T)).1 (hT T)
      refine ⟨⟨fun T => πF F 1 (j - q) (H T), (mem_Csub F j).2 fun T b => proj_mem F j hq _ b⟩, ?_⟩
      apply Subtype.ext
      funext T
      show F.dmap 0 (πF F 1 (j - q) (H T)) = x.1 T
      rw [dmap_proj, hH T, proj_self F j hq _ (hxm T)]
    · refine ⟨0, ?_⟩
      rw [map_zero]
      apply Subtype.ext
      funext T
      exact (zero_of_lt F j (by omega) (x.1 T) (hxm T)).symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    funext T
    exact (hR.2.1 _).2 ⟨y.1 T, rfl⟩

theorem dc_hkr (hR : F.IsResolution) (p q : ℕ) :
    LinearMap.ker ((dc F j).h p q) = LinearMap.range ((dc F j).h (p + 1) q) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hT : ∀ T, F.dmap p (x.1 T) = 0 := fun T => congrFun (congrArg Subtype.val hx) T
    have hxm := (mem_Csub F j).1 x.2
    by_cases hq : q ≤ j
    · choose H hH using fun T => (hR.2.2 p (x.1 T)).1 (hT T)
      refine ⟨⟨fun T => πF F (p + 2) (j - q) (H T), (mem_Csub F j).2 fun T b => proj_mem F j hq _ b⟩, ?_⟩
      apply Subtype.ext
      funext T
      show F.dmap (p + 1) (πF F (p + 2) (j - q) (H T)) = x.1 T
      rw [dmap_proj, hH T, proj_self F j hq _ (hxm T)]
    · refine ⟨0, ?_⟩
      rw [map_zero]
      apply Subtype.ext
      funext T
      exact (zero_of_lt F j (by omega) (x.1 T) (hxm T)).symm
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    funext T
    exact (hR.2.2 p _).2 ⟨y.1 T, rfl⟩

end GoodFields

end Inst
end P1MINRES

namespace P1MINRES
namespace Inst

open MvPolynomial P5P81K P1KOSZ

section Columns

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {Δ : Finset (Finset V)}
variable (F : GrFreeRes K V Δ) (j : ℕ)

/-- The empty vertex set. -/
def e0 : KS V 0 := ⟨∅, Finset.card_empty⟩

theorem KS0_eq (T : KS V 0) : T = e0 := Subtype.ext (Finset.card_eq_zero.1 T.2)

theorem dc_gsurj (p : ℕ) : Function.Surjective ((dc F j).γ p) := by
  intro c
  refine ⟨⟨fun _ b => if h : F.deg p b = j then C (c ⟨b, h⟩) else 0, (mem_Csub F j).2 fun T b => ?_⟩, ?_⟩
  · by_cases h : F.deg p b = j
    · rw [dif_pos h]
      apply mem_pc_of_hom (by omega)
      rw [show j - (0 + F.deg p b) = 0 by omega]
      exact isHomogeneous_C _ _
    · rw [dif_neg h]; exact Submodule.zero_mem _
  · funext b
    show constantCoeff (if h : F.deg p b.1 = j then C (c ⟨b.1, h⟩) else 0) = c b
    rw [dif_pos b.2, constantCoeff_C]

theorem dc_gkr (hK : KACYC) (p : ℕ) :
    LinearMap.ker ((dc F j).γ p) = LinearMap.range ((dc F j).v p 0) := by
  obtain ⟨-, hK0, -⟩ := hK K V
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hxm := (mem_Csub F j).1 x.2
    have hb : ∀ b, ∃ g ∈ gradedS K V 1 (j - F.deg p b), kdS K V 0 g = fun _ => x.1 e0 b := by
      intro b
      by_cases hlt : F.deg p b < j
      · exact hK0 (j - F.deg p b) (by omega) _ (by
          have := pc_hom (hxm e0 b) (by omega); rwa [show j - (0 + F.deg p b) = j - F.deg p b by omega] at this)
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        funext T
        by_cases heq : F.deg p b = j
        · have hc : constantCoeff (x.1 e0 b) = 0 := congrFun hx ⟨b, heq⟩
          have hh := pc_hom (hxm e0 b) (by omega)
          rw [show j - (0 + F.deg p b) = 0 by omega] at hh
          have hz : x.1 e0 b = 0 := by
            rw [← homogeneousComponent_eq_self hh, homogeneousComponent_zero, ← constantCoeff_eq, hc, C_0]
          exact hz.symm
        · exact (pc_zero_of_lt (hxm e0 b) (by omega)).symm
    choose g hg hgv using hb
    refine ⟨⟨fun T b => g b T, (mem_Csub F j).2 fun T b => ?_⟩, ?_⟩
    · exact pc_shift j (Submodule.mem_pi.1 (hg b) T (Set.mem_univ _)) le_rfl
    · apply Subtype.ext
      funext T b
      show kdS K V 0 (g b) T = x.1 T b
      rw [hgv b, KS0_eq T]
  · rintro ⟨y, rfl⟩
    funext b
    show constantCoeff (kdS K V 0 (fun T' => y.1 T' b.1) e0) = 0
    simp only [kdS, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs <;> simp [constantCoeff_X]

theorem dc_vkr (hK : KACYC) (p q : ℕ) :
    LinearMap.ker ((dc F j).v p q) = LinearMap.range ((dc F j).v p (q + 1)) := by
  obtain ⟨hdd, -, hKq⟩ := hK K V
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hxm := (mem_Csub F j).1 x.2
    have hb : ∀ b, ∃ g ∈ gradedS K V (q + 2) (j - F.deg p b), kdS K V (q + 1) g = fun T' => x.1 T' b := by
      intro b
      refine hKq (j - F.deg p b) q (fun T' => x.1 T' b)
        (Submodule.mem_pi.2 fun T _ => pc_unshift j (hxm T b) (by omega)) ?_
      funext T
      exact congrFun (congrFun (congrArg Subtype.val hx) T) b
    choose g hg hgv using hb
    refine ⟨⟨fun T b => g b T, (mem_Csub F j).2 fun T b =>
      pc_shift j (Submodule.mem_pi.1 (hg b) T (Set.mem_univ _)) (by omega)⟩, ?_⟩
    apply Subtype.ext
    funext T b
    show kdS K V (q + 1) (g b) T = x.1 T b
    rw [hgv b]
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    funext T b
    exact congrFun (hdd q (fun T' => y.1 T' b)) T

theorem dc_good (hR : F.IsResolution) (hM : F.Minimal) (hK : KACYC) : (dc F j).Good where
  comm := dc_comm F j
  av := dc_av F j
  gh := dc_gh F j hM
  asurj := dc_asurj F j hR
  akr := dc_akr F j hR
  hkr := dc_hkr F j hR
  gsurj := dc_gsurj F j
  gkr := dc_gkr F j hK
  vkr := dc_vkr F j hK

end Columns

section Glue

variable {K : Type} [Field K]

theorem finrank_quot_transfer {A M : Type} [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
    (ι : A →ₗ[K] M) (hι : Function.Injective ι) (Z Bd : Submodule K A) (Z' Bd' : Submodule K M)
    (hZ : ∀ x, x ∈ Z ↔ ι x ∈ Z') (hZ' : ∀ y ∈ Z', ∃ x, ι x = y) (hB : ∀ x, x ∈ Bd ↔ ι x ∈ Bd') :
    Module.finrank K (↥Z ⧸ Bd.comap Z.subtype) = Module.finrank K (↥Z' ⧸ Bd'.comap Z'.subtype) := by
  let f : ↥Z →ₗ[K] ↥Z' := (ι ∘ₗ Z.subtype).codRestrict Z' (fun x => (hZ _).1 x.2)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (hι (congrArg Subtype.val hab))
    · intro y
      obtain ⟨x, hx⟩ := hZ' y.1 y.2
      refine ⟨⟨x, (hZ x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let e : ↥Z ≃ₗ[K] ↥Z' := LinearEquiv.ofBijective f hf
  have h : (Bd.comap Z.subtype).map (e : ↥Z →ₗ[K] ↥Z') = Bd'.comap Z'.subtype := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hB x.1).1 hx
    · intro hy
      obtain ⟨x, hx⟩ := hf.2 y
      refine ⟨x, (hB x.1).2 ?_, hx⟩
      have : ι x.1 = y.1 := congrArg Subtype.val hx
      rw [this]; exact hy
  exact (Submodule.Quotient.equiv _ _ e h).finrank_eq

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {Δ : Finset (Finset V)}

theorem finrank_H (F : GrFreeRes K V Δ) (j n : ℕ) : Module.finrank K ((dc F j).H n) = kBetti K Δ n j := by
  let ι : (dc F j).A n →ₗ[K] KChain K Δ n := (gradedChain K Δ n j).subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have hB : ∀ x, x ∈ LinearMap.range ((dc F j).dA n) ↔ ι x ∈ kBnd K Δ n j := by
    intro x
    rw [LinearMap.mem_range]
    show _ ↔ ι x ∈ (gradedChain K Δ (n + 1) j).map (Dk K Δ n)
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy⟩ => ⟨(y : ↥(gradedChain K Δ (n + 1) j)).1, Subtype.prop (y : ↥(gradedChain K Δ (n + 1) j)),
        congrArg Subtype.val hy⟩,
      fun ⟨y, hy, hyx⟩ => ⟨(⟨y, hy⟩ : ↥(gradedChain K Δ (n + 1) j)), Subtype.ext hyx⟩⟩
  unfold Asm.DC.H kBetti
  cases n with
  | zero =>
    refine finrank_quot_transfer ι hι _ _ _ _ (fun x => ?_) (fun y hy => ⟨⟨y, hy⟩, rfl⟩) hB
    exact ⟨fun _ => Subtype.prop (x : ↥(gradedChain K Δ 0 j)), fun _ => Submodule.mem_top⟩
  | succ m =>
    refine finrank_quot_transfer ι hι _ _ _ _ (fun x => ?_) (fun y hy => ⟨⟨y, hy.1⟩, rfl⟩) hB
    show x ∈ LinearMap.ker ((dc F j).dA m) ↔ ι x ∈ gradedChain K Δ (m + 1) j ⊓ LinearMap.ker (Dk K Δ m)
    rw [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_ker]
    exact ⟨fun hx => ⟨Subtype.prop (x : ↥(gradedChain K Δ (m + 1) j)), congrArg Subtype.val hx⟩,
      fun hx => Subtype.ext hx.2⟩

end Glue

/-- **The resolution sentence from the Koszul complex of `S`.** -/
theorem minres_of_kacyc (hK : KACYC) : MINRES := by
  intro K _ V _ _ _ Δ F hR hM i j
  obtain ⟨e⟩ := Asm.DC.assembly i (dc F j) (dc_good F j hR hM hK)
  rw [GrFreeRes.genCount, ← Module.finrank_fintype_fun_eq_card K, ← finrank_H F j i]
  exact e.finrank_eq.symm

end Inst
end P1MINRES

namespace P1MINRES
namespace Inst

open MvPolynomial P5P81K P1KOSZ

section KacycProof

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

theorem isComplex_univ : F1.IsComplex (Finset.univ : Finset (Finset V)) :=
  ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩

theorem faceIdeal_univ : faceIdeal K (Finset.univ : Finset (Finset V)) = ⊥ := by
  unfold faceIdeal
  rw [Ideal.span_eq_bot]
  rintro p ⟨s, hs, -⟩
  exact absurd (Finset.mem_univ _) hs

theorem cls_univ_inj {a b : MvPolynomial V K}
    (h : cls K (Finset.univ : Finset (Finset V)) a = cls K Finset.univ b) : a = b := by
  have : a - b ∈ faceIdeal K (Finset.univ : Finset (Finset V)) := Ideal.Quotient.eq.1 h
  rw [faceIdeal_univ, Ideal.mem_bot, sub_eq_zero] at this
  exact this

theorem Dk_cls (Δ : Finset (Finset V)) (q : ℕ) (f : KS V (q + 1) → MvPolynomial V K) :
    Dk K Δ q (fun T => cls K Δ (f T)) = fun T => cls K Δ (kdS K V q f T) := by
  funext T
  simp only [Dk, kdS, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [map_mul, map_pow, map_neg, map_one]

theorem kBetti_univ (i j : ℕ) (hj : 0 < j) : kBetti K (Finset.univ : Finset (Finset V)) i j = 0 := by
  rw [HochPort.kBetti_decomp K _ isComplex_univ i j]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hne : β ≠ 0 := by
    rintro rfl
    rw [Finset.mem_finsuppAntidiag] at hβ
    have := hβ.1
    simp at this
    omega
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ β.support := by
    by_contra h
    push_neg at h
    exact hne (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
  haveI := HochPort.subsingleton_koszulSubsetHomology_of_mem K (HochPort.srQ_up isComplex_univ β) hv₀
    (fun s _ _ => Finset.mem_univ _) i
  exact Module.finrank_zero_of_subsingleton

theorem fd_graded (i j : ℕ) : FiniteDimensional K ↥(gradedChain K (Finset.univ : Finset (Finset V)) i j) := by
  by_cases hij : i ≤ j
  · haveI : Module.Finite K ↥(piece K (Finset.univ : Finset (Finset V)) (j - i)) :=
      Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg (σ := V) (R := K) (j - i)).map _)
    have hle : gradedChain K (Finset.univ : Finset (Finset V)) i j =
        Submodule.pi Set.univ (fun _ => piece K (Finset.univ : Finset (Finset V)) (j - i)) := by
      simp only [gradedChain, if_pos hij]
    rw [hle]
    let ι : ↥(Submodule.pi Set.univ (fun _ : KS V i => piece K (Finset.univ : Finset (Finset V)) (j - i))) →ₗ[K]
        (KS V i → ↥(piece K (Finset.univ : Finset (Finset V)) (j - i))) :=
      { toFun := fun x T => ⟨x.1 T, x.2 T (Set.mem_univ _)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective ι
      (fun a b h => Subtype.ext (funext fun T => congrArg Subtype.val (congrFun h T)))
  · have hle : gradedChain K (Finset.univ : Finset (Finset V)) i j = ⊥ := by
      simp only [gradedChain, if_neg hij]
    rw [hle]
    infer_instance

theorem cyc_bnd (i j : ℕ) (hj : 0 < j) (x : KChain K (Finset.univ : Finset (Finset V)) i)
    (hx : x ∈ kCyc K (Finset.univ : Finset (Finset V)) i j) : x ∈ kBnd K (Finset.univ : Finset (Finset V)) i j := by
  haveI := fd_graded (K := K) (V := V) i j
  have hle : kCyc K (Finset.univ : Finset (Finset V)) i j ≤ gradedChain K Finset.univ i j := by
    cases i with
    | zero => exact le_rfl
    | succ m => exact inf_le_left
  haveI : FiniteDimensional K ↥(kCyc K (Finset.univ : Finset (Finset V)) i j) :=
    Submodule.finiteDimensional_of_le hle
  have h0 := kBetti_univ (K := K) (V := V) i j hj
  unfold kBetti at h0
  have := (finrank_zero_iff_forall_zero.1 h0) (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- A homogeneous preimage of a chain of the face ring of the full simplex. -/
theorem lift_graded (q d : ℕ) (u : KChain K (Finset.univ : Finset (Finset V)) q)
    (hu : u ∈ gradedChain K Finset.univ q d) :
    ∃ g ∈ gradedS K V q d, (fun T => cls K Finset.univ (g T)) = u := by
  by_cases hqd : q ≤ d
  · simp only [gradedChain, if_pos hqd, Submodule.mem_pi] at hu
    have hT : ∀ T, ∃ r : MvPolynomial V K, r ∈ homogeneousSubmodule V K (d - q) ∧ cls K Finset.univ r = u T :=
      fun T => Submodule.mem_map.1 (hu T (Set.mem_univ _))
    choose g hg1 hg2 using hT
    exact ⟨g, Submodule.mem_pi.2 fun T _ => mem_pc_of_hom hqd (hg1 T), funext hg2⟩
  · simp only [gradedChain, if_neg hqd, Submodule.mem_bot] at hu
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [hu]; funext T; simp

theorem cls_graded (q d : ℕ) (f : KS V q → MvPolynomial V K) (hf : f ∈ gradedS K V q d) :
    (fun T => cls K (Finset.univ : Finset (Finset V)) (f T)) ∈ gradedChain K Finset.univ q d := by
  have hf' : ∀ T, f T ∈ pc K V d q := fun T => Submodule.mem_pi.1 hf T (Set.mem_univ _)
  by_cases hqd : q ≤ d
  · simp only [gradedChain, if_pos hqd, Submodule.mem_pi]
    exact fun T _ => Submodule.mem_map_of_mem (pc_hom (hf' T) hqd)
  · simp only [gradedChain, if_neg hqd, Submodule.mem_bot]
    funext T
    rw [pc_zero_of_lt (hf' T) (by omega), map_zero]; rfl

end KacycProof

/-- **The Koszul complex of `S`**, proved. -/
theorem kacyc : KACYC := by
  intro K _ V _ _ _
  refine ⟨fun q f => ?_, fun d hd p hp => ?_, fun d q f hf hz => ?_⟩
  · funext T
    apply cls_univ_inj (K := K) (V := V)
    have h1 := congrFun (Dk_cls (K := K) (Finset.univ : Finset (Finset V)) q (kdS K V (q + 1) f)) T
    have h2 := Dk_cls (K := K) (Finset.univ : Finset (Finset V)) (q + 1) f
    rw [← h1, ← h2, HXP1KOSZOAux.differential_squared]
    simp
  · have hx : (fun _ : KS V 0 => cls K (Finset.univ : Finset (Finset V)) p) ∈
        kCyc K (Finset.univ : Finset (Finset V)) 0 d := by
      show _ ∈ gradedChain K _ 0 d
      simp only [gradedChain, if_pos (Nat.zero_le d), Submodule.mem_pi]
      exact fun T _ => Submodule.mem_map_of_mem (by rw [Nat.sub_zero]; exact hp)
    obtain ⟨u, hu, hux⟩ := Submodule.mem_map.1 (cyc_bnd 0 d hd _ hx)
    obtain ⟨g, hg, hgu⟩ := lift_graded 1 d u hu
    refine ⟨g, hg, funext fun T => cls_univ_inj (K := K) (V := V) ?_⟩
    have := congrFun (Dk_cls (K := K) (Finset.univ : Finset (Finset V)) 0 g) T
    rw [← this, hgu, hux]
  · have hx : (fun T => cls K (Finset.univ : Finset (Finset V)) (f T)) ∈
        kCyc K (Finset.univ : Finset (Finset V)) (q + 1) d := by
      refine ⟨cls_graded (q + 1) d f hf, ?_⟩
      show Dk K _ q _ = 0
      rw [Dk_cls, hz]
      funext T; simp
    by_cases hd : ¬ 0 < d
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      funext T
      exact (pc_zero_of_lt (Submodule.mem_pi.1 hf T (Set.mem_univ _)) (by omega)).symm
    push_neg at hd
    obtain ⟨u, hu, hux⟩ := Submodule.mem_map.1 (cyc_bnd (q + 1) d hd _ hx)
    obtain ⟨g, hg, hgu⟩ := lift_graded (q + 2) d u hu
    refine ⟨g, hg, funext fun T => cls_univ_inj (K := K) (V := V) ?_⟩
    have := congrFun (Dk_cls (K := K) (Finset.univ : Finset (Finset V)) (q + 1) g) T
    rw [← this, hgu, hux]

end Inst
end P1MINRES

namespace P1MINRES

/-- The resolution sentence, with no hypothesis. -/
theorem minres : MINRES := Inst.minres_of_kacyc Inst.kacyc

/-- The earlier paper on shellings, Corollary 6.3 (3): the last module of the minimal resolution, both parking complexes. -/
theorem c63min : C63MIN := c63min_of_minres minres

end P1MINRES

namespace P1MINRES
namespace Example

open MvPolynomial P5P81K

/-- The index sets of the resolution `0 → S → K[full simplex] → 0`. -/
def exB : ℕ → Type
  | 0 => Unit
  | _ + 1 => Empty

/-- Their finiteness. -/
def exFin : ∀ i, Fintype (exB i)
  | 0 => inferInstanceAs (Fintype Unit)
  | _ + 1 => inferInstanceAs (Fintype Empty)

variable (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The resolution `0 → S → K[full simplex] → 0` (the face ideal of the full simplex is zero). -/
noncomputable def exRes : GrFreeRes K V (Finset.univ : Finset (Finset V)) where
  B := exB
  fin := exFin
  deg _ _ := 0
  D _ b _ := (b : Empty).elim
  g _ := 1
  D_hom _ b _ := (b : Empty).elim
  g_hom _ := by apply isHomogeneous_one

theorem nonvacuous : ∃ F : GrFreeRes K V (Finset.univ : Finset (Finset V)), F.IsResolution ∧ F.Minimal := by
  refine ⟨exRes K V, ⟨?_, fun f => ⟨fun hf => ?_, ?_⟩, fun i f => ⟨fun _ => ?_, fun _ => ?_⟩⟩, fun _ b _ => (b : Empty).elim⟩
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨fun _ => p, ?_⟩
    show cls K _ (∑ _b : Unit, p * 1) = _
    simp
  · refine ⟨fun b => (b : Empty).elim, ?_⟩
    funext b'
    have h0 : f () = 0 := by
      have : cls K (Finset.univ : Finset (Finset V)) (∑ _b : Unit, f () * 1) = cls K Finset.univ 0 := by
        rw [map_zero]; exact hf
      have := Inst.cls_univ_inj (K := K) (V := V) this
      simpa using this
    show (∑ b : Empty, _) = f b'
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact h0.symm
  · rintro ⟨h, rfl⟩
    show cls K _ (∑ b : Unit, (∑ c : Empty, (exRes K V).D 0 c b * h c) * 1) = 0
    simp
  · refine ⟨fun b => (b : Empty).elim, ?_⟩
    funext b
    exact (b : Empty).elim
  · funext b'
    exact Finset.sum_eq_zero fun b _ => (b : Empty).elim

end Example
end P1MINRES

namespace P1MINRES
namespace Ex

open MvPolynomial P5P81K P1KOSZ Inst

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- The degree-`e` part of a vector with basis degrees `deg`. -/
noncomputable def πg {B : Type} (deg : B → ℕ) (e : ℕ) (f : B → MvPolynomial V K) : B → MvPolynomial V K :=
  fun b => if deg b ≤ e then homogeneousComponent (e - deg b) (f b) else 0

/-- `f` is homogeneous of degree `d` (coordinate `b` of degree `d - deg b`, zero when negative). -/
def HomVec {B : Type} (deg : B → ℕ) (d : ℕ) (f : B → MvPolynomial V K) : Prop := ∀ b, f b ∈ pc K V d (deg b)

theorem πg_hom {B : Type} (deg : B → ℕ) (e : ℕ) (f : B → MvPolynomial V K) : HomVec deg e (πg deg e f) := by
  intro b
  unfold πg
  split_ifs with h
  · exact mem_pc_of_hom h (homogeneousComponent_isHomogeneous _ _)
  · exact Submodule.zero_mem _

theorem πg_sum {B ι : Type} [Fintype ι] (deg : B → ℕ) (e : ℕ) (f : ι → B → MvPolynomial V K) :
    πg deg e (∑ i, f i) = ∑ i, πg deg e (f i) := by
  funext b
  simp only [πg, Finset.sum_apply]
  split_ifs <;> simp [map_sum]

theorem πg_zero {B : Type} (deg : B → ℕ) (e : ℕ) : πg deg e (0 : B → MvPolynomial V K) = 0 := by
  funext b; simp [πg]

theorem πg_smul {B : Type} {deg : B → ℕ} {dv : ℕ} {v : B → MvPolynomial V K} (hv : HomVec deg dv v)
    (p : MvPolynomial V K) (e : ℕ) :
    πg deg e (p • v) = if dv ≤ e then homogeneousComponent (e - dv) p • v else 0 := by
  funext b
  simp only [πg, Pi.smul_apply, smul_eq_mul]
  by_cases hb : deg b ≤ dv
  · have hv' := pc_hom (hv b) hb
    rw [mul_comm p, hc_mul_hom hv']
    by_cases he : deg b ≤ e
    · by_cases hde : dv ≤ e
      · rw [if_pos he, if_pos (by omega), if_pos hde, Pi.smul_apply, smul_eq_mul,
          show e - deg b - (dv - deg b) = e - dv by omega, mul_comm]
      · rw [if_pos he, if_neg (by omega), if_neg hde, Pi.zero_apply]
    · rw [if_neg he, if_neg (by omega), Pi.zero_apply]
  · have hz := pc_zero_of_lt (hv b) (by omega)
    split_ifs <;> simp [hz]

theorem sum_hc_range (p : MvPolynomial V K) (N : ℕ) (hN : p.totalDegree < N) :
    ∑ k ∈ Finset.range N, homogeneousComponent k p = p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  rw [← Finset.sum_range_add_sum_Ico _ (show p.totalDegree + 1 ≤ N by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun k hk =>
    homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_Ico] at hk; omega), add_zero]

theorem decomp {B : Type} [Fintype B] (deg : B → ℕ) (f : B → MvPolynomial V K) :
    ∃ E : ℕ, f = ∑ e ∈ Finset.range E, πg deg e f := by
  refine ⟨∑ b, (deg b + (f b).totalDegree + 1), ?_⟩
  funext b
  rw [Finset.sum_apply]
  simp only [πg]
  have hb : deg b + (f b).totalDegree + 1 ≤ ∑ b, (deg b + (f b).totalDegree + 1) :=
    Finset.single_le_sum (f := fun b => deg b + (f b).totalDegree + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [← Finset.sum_range_add_sum_Ico _ (show deg b ≤ ∑ b, (deg b + (f b).totalDegree + 1) by omega)]
  rw [Finset.sum_eq_zero (s := Finset.range (deg b)) fun e he => if_neg (by rw [Finset.mem_range] at he; omega),
    zero_add, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  exact (sum_hc_range _ _ (by omega)).symm

/-- A homogeneous generating family of size `n` of `M`. -/
def GenN {B : Type} (deg : B → ℕ) (M : Submodule (MvPolynomial V K) (B → MvPolynomial V K)) (n : ℕ) : Prop :=
  ∃ (gen : Fin n → (B → MvPolynomial V K)) (dg : Fin n → ℕ), (∀ c, gen c ∈ M ∧ HomVec deg (dg c) (gen c)) ∧
    Submodule.span (MvPolynomial V K) (Set.range gen) = M

theorem genN_exists {B : Type} [Fintype B] (deg : B → ℕ) (M : Submodule (MvPolynomial V K) (B → MvPolynomial V K))
    (hM : ∀ x ∈ M, ∀ e, πg deg e x ∈ M) : ∃ n, GenN deg M n := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian M : M.FG)
  choose E hE using fun x : B → MvPolynomial V K => decomp deg x
  let T := s.sigma (fun x => Finset.range (E x))
  let gen0 : T → (B → MvPolynomial V K) := fun t => πg deg t.1.2 t.1.1
  have hmem : ∀ t : T, gen0 t ∈ M := fun t => by
    have ht := t.2
    rw [Finset.mem_sigma] at ht
    exact hM _ (hs ▸ Submodule.subset_span ht.1) _
  refine ⟨Fintype.card T, fun c => gen0 ((Fintype.equivFin T).symm c), fun c => ((Fintype.equivFin T).symm c).1.2,
    fun c => ⟨hmem _, πg_hom _ _ _⟩, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hmem _
  · rw [← hs, Submodule.span_le]
    intro x hx
    have hx' : (∑ e ∈ Finset.range (E x), πg deg e x) ∈
        Submodule.span (MvPolynomial V K) (Set.range fun c => gen0 ((Fintype.equivFin T).symm c)) :=
      Submodule.sum_mem _ fun e he => Submodule.subset_span
        ⟨(Fintype.equivFin T) ⟨⟨x, e⟩, Finset.mem_sigma.2 ⟨hx, he⟩⟩, by simp [gen0]⟩
    rwa [← hE x] at hx'

/-- The relation lemma: a homogeneous generating family of least size has only relations with coefficients in the
ideal of the variables. -/
theorem rel_min {B : Type} [Fintype B] (deg : B → ℕ) (M : Submodule (MvPolynomial V K) (B → MvPolynomial V K))
    (n : ℕ) (hmin : ∀ m < n, ¬ GenN deg M m) (gen : Fin n → (B → MvPolynomial V K)) (dg : Fin n → ℕ)
    (hg : ∀ c, gen c ∈ M ∧ HomVec deg (dg c) (gen c)) (hsp : Submodule.span (MvPolynomial V K) (Set.range gen) = M)
    (a : Fin n → MvPolynomial V K) (ha : ∑ c, a c • gen c = 0) (c0 : Fin n) : constantCoeff (a c0) = 0 := by
  by_contra hne
  cases n with
  | zero => exact c0.elim0
  | succ m =>
    have hproj : ∑ c, πg deg (dg c0) (a c • gen c) = 0 := by rw [← πg_sum, ha, πg_zero]
    rw [Finset.sum_congr rfl (fun c _ => πg_smul (hg c).2 (a c) (dg c0))] at hproj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), if_pos le_rfl, Nat.sub_self,
      homogeneousComponent_zero] at hproj
    let gen' : Fin m → (B → MvPolynomial V K) := fun i => gen (c0.succAbove i)
    have hin : ∀ c, c ≠ c0 → gen c ∈ Submodule.span (MvPolynomial V K) (Set.range gen') := by
      intro c hc
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
      exact Submodule.subset_span ⟨i, rfl⟩
    have hrest : (∑ c ∈ Finset.univ.erase c0, (if dg c ≤ dg c0 then
        (homogeneousComponent (dg c0 - dg c) (a c) : MvPolynomial V K) • gen c else 0) : B → MvPolynomial V K) ∈
        Submodule.span (MvPolynomial V K) (Set.range gen') := by
      refine Submodule.sum_mem _ fun c hc => ?_
      split_ifs
      · exact Submodule.smul_mem _ _ (hin c (Finset.ne_of_mem_erase hc))
      · exact Submodule.zero_mem _
    have h0 : (C ((a c0).coeff 0) : MvPolynomial V K) • gen c0 ∈ Submodule.span (MvPolynomial V K) (Set.range gen') := by
      rw [eq_neg_of_add_eq_zero_left hproj]
      exact Submodule.neg_mem _ hrest
    have hc0 : gen c0 ∈ Submodule.span (MvPolynomial V K) (Set.range gen') := by
      have hu : ((a c0).coeff 0) ≠ 0 := hne
      have := Submodule.smul_mem _ (C ((a c0).coeff 0)⁻¹) h0
      rwa [smul_smul, ← C_mul, inv_mul_cancel₀ hu, C_1, one_smul] at this
    refine hmin m (Nat.lt_succ_self m) ⟨gen', fun i => dg (c0.succAbove i), fun i => hg _, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hg _).1
    · rw [← hsp, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      by_cases hc : c = c0
      · rw [hc]; exact hc0
      · exact hin c hc

/-- A stage of the construction: basis degrees and the graded kernel still to be resolved, inside the ideal of the variables. -/
structure Stage (K V : Type) [Field K] where
  B : Type
  fin : Fintype B
  deg : B → ℕ
  M : Submodule (MvPolynomial V K) (B → MvPolynomial V K)
  graded : ∀ x ∈ M, ∀ e, πg deg e x ∈ M
  inm : ∀ x ∈ M, ∀ b, constantCoeff (x b) = 0

instance instStageFin (s : Stage K V) : Fintype s.B := s.fin

open Classical in
/-- The least size of a homogeneous generating family of the stage's kernel. -/
noncomputable def nN (s : Stage K V) : ℕ := Nat.find (genN_exists s.deg s.M s.graded)

open Classical in
theorem nN_spec (s : Stage K V) : GenN s.deg s.M (nN s) := Nat.find_spec (genN_exists s.deg s.M s.graded)

/-- Its generators. -/
noncomputable def gG (s : Stage K V) : Fin (nN s) → (s.B → MvPolynomial V K) := (nN_spec s).choose

/-- Their degrees. -/
noncomputable def dG (s : Stage K V) : Fin (nN s) → ℕ := (nN_spec s).choose_spec.choose

theorem gG_spec (s : Stage K V) : (∀ c, gG s c ∈ s.M ∧ HomVec s.deg (dG s c) (gG s c)) ∧
    Submodule.span (MvPolynomial V K) (Set.range (gG s)) = s.M := (nN_spec s).choose_spec.choose_spec

/-- The map `e_c ↦ gG s c`. -/
noncomputable def combo (s : Stage K V) : (Fin (nN s) → MvPolynomial V K) →ₗ[MvPolynomial V K] (s.B → MvPolynomial V K) where
  toFun a := ∑ c, a c • gG s c
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

theorem combo_apply (s : Stage K V) (a : Fin (nN s) → MvPolynomial V K) (b : s.B) :
    combo s a b = ∑ c, a c * gG s c b := by
  show (∑ c, a c • gG s c) b = _
  rw [Finset.sum_apply]
  rfl

theorem combo_graded (s : Stage K V) (a : Fin (nN s) → MvPolynomial V K) (ha : combo s a = 0) (e : ℕ) :
    combo s (πg (dG s) e a) = 0 := by
  have h := congrArg (πg s.deg e) ha
  rw [πg_zero] at h
  show ∑ c, πg (dG s) e a c • gG s c = 0
  rw [← h]
  show _ = πg s.deg e (∑ c, a c • gG s c)
  rw [πg_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [πg_smul ((gG_spec s).1 c).2]
  simp only [πg]
  split_ifs <;> simp

open Classical in
/-- The next stage: the kernel of `combo`, with the generator degrees. -/
noncomputable def next (s : Stage K V) : Stage K V where
  B := Fin (nN s)
  fin := inferInstance
  deg := dG s
  M := LinearMap.ker (combo s)
  graded x hx e := combo_graded s x hx e
  inm x hx c := rel_min s.deg s.M (nN s) (fun m hm => Nat.find_min (genN_exists s.deg s.M s.graded) hm) (gG s) (dG s)
    (gG_spec s).1 (gG_spec s).2 x hx c

/-- Size of `F_0`: zero when the face ring is zero, else one. -/
noncomputable def k0 (Δ : Finset (Finset V)) : ℕ := by
  classical exact if (1 : MvPolynomial V K) ∈ faceIdeal K Δ then 0 else 1

/-- The sum of the coordinates. -/
noncomputable def sumMap (n : ℕ) : (Fin n → MvPolynomial V K) →ₗ[MvPolynomial V K] MvPolynomial V K where
  toFun f := ∑ b, f b
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

theorem k0_one (Δ : Finset (Finset V)) (b : Fin (k0 (K := K) Δ)) : (1 : MvPolynomial V K) ∉ faceIdeal K Δ := by
  intro h
  have : k0 (K := K) Δ = 0 := by unfold k0; simp [h]
  exact (this ▸ b).elim0

/-- The first stage: `F_0 = S^{k0}` with `e_b ↦ 1`, its kernel the face ideal. -/
noncomputable def stage0 (Δ : Finset (Finset V)) : Stage K V where
  B := Fin (k0 (K := K) Δ)
  fin := inferInstance
  deg _ := 0
  M := Submodule.comap (sumMap (k0 (K := K) Δ)) (faceIdeal K Δ)
  graded x hx e := by
    have h1 := faceIdeal_hc Δ hx e
    rw [show sumMap (k0 (K := K) Δ) x = ∑ b, x b from rfl, map_sum] at h1
    show ∑ b, πg (fun _ => 0) e x b ∈ faceIdeal K Δ
    simpa [πg] using h1
  inm x hx b := by
    have h1 := k0_one (K := K) Δ b
    have hk : k0 (K := K) Δ = 1 := by unfold k0; simp [h1]
    have hxb : x b ∈ faceIdeal K Δ := by
      have : (∑ c, x c) = x b := by
        rw [Finset.sum_eq_single b (fun c _ hc => absurd (Fin.ext (by have := c.2; have := b.2; omega)) hc)
          (fun h => absurd (Finset.mem_univ b) h)]
      have hx' : (∑ c, x c) ∈ faceIdeal K Δ := hx
      rwa [this] at hx'
    by_contra hne
    have h0 := faceIdeal_hc Δ hxb 0
    rw [homogeneousComponent_zero, ← constantCoeff_eq] at h0
    have := Ideal.mul_mem_left _ (C (constantCoeff (x b))⁻¹) h0
    rw [← C_mul, inv_mul_cancel₀ hne, C_1] at this
    exact h1 this

/-- The stages. -/
noncomputable def stage (Δ : Finset (Finset V)) : ℕ → Stage K V
  | 0 => stage0 Δ
  | i + 1 => next (stage Δ i)

/-- The minimal graded free resolution. -/
noncomputable def minRes (Δ : Finset (Finset V)) : GrFreeRes K V Δ where
  B i := (stage (K := K) Δ i).B
  fin i := (stage (K := K) Δ i).fin
  deg i := (stage (K := K) Δ i).deg
  D i c b := gG (stage (K := K) Δ i) c b
  g _ := 1
  D_hom i c b := by
    have h := ((gG_spec (stage (K := K) Δ i)).1 c).2 b
    rw [mem_pc] at h
    refine ⟨?_, fun hlt => h.2 hlt⟩
    by_cases hle : (stage (K := K) Δ i).deg b ≤ dG (stage (K := K) Δ i) c
    · exact h.1 hle
    · rw [h.2 (by omega)]; exact isHomogeneous_zero _ _ _
  g_hom _ := by
    show (1 : MvPolynomial V K).IsHomogeneous 0
    apply isHomogeneous_one

theorem dmap_minRes (Δ : Finset (Finset V)) (i : ℕ) (f : (minRes (K := K) Δ).B (i + 1) → MvPolynomial V K) :
    (minRes (K := K) Δ).dmap i f = combo (stage (K := K) Δ i) f := by
  funext b
  exact (Finset.sum_congr rfl fun c _ => mul_comm _ _).trans (combo_apply _ _ _).symm

theorem mem_range_combo (s : Stage K V) (x : s.B → MvPolynomial V K) : x ∈ s.M ↔ ∃ a, combo s a = x := by
  rw [← (gG_spec s).2, Submodule.mem_span_range_iff_exists_fun]
  rfl

theorem minRes_res (Δ : Finset (Finset V)) : (minRes (K := K) Δ).IsResolution ∧ (minRes (K := K) Δ).Minimal := by
  refine ⟨⟨?_, fun f => ?_, fun i f => ?_⟩, fun i c b => ?_⟩
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨fun _ => p, ?_⟩
    show cls K Δ (∑ _b : Fin (k0 (K := K) Δ), p * 1) = _
    by_cases h : (1 : MvPolynomial V K) ∈ faceIdeal K Δ
    · have htop : faceIdeal K Δ = ⊤ := (Ideal.eq_top_iff_one _).2 h
      have e1 : ∀ q : MvPolynomial V K, cls K Δ q = 0 := fun q => Ideal.Quotient.eq_zero_iff_mem.2 (htop ▸ Submodule.mem_top)
      rw [e1]; exact (e1 p).symm
    · have hk : k0 (K := K) Δ = 1 := by unfold k0; simp [h]
      rw [Fin.sum_univ_eq_sum_range (fun _ => p * 1), hk]
      simp
  · have e1 : (minRes (K := K) Δ).aug f = 0 ↔ f ∈ (stage (K := K) Δ 0).M := by
      have h2 : (minRes (K := K) Δ).aug f = cls K Δ (sumMap (k0 (K := K) Δ) f) := by
        show cls K Δ (∑ b, f b * 1) = cls K Δ (∑ b, f b)
        simp only [mul_one]
      rw [h2]
      exact Ideal.Quotient.eq_zero_iff_mem (I := faceIdeal K Δ)
    exact e1.trans ((mem_range_combo (stage (K := K) Δ 0) f).trans
      ⟨fun ⟨a, ha⟩ => ⟨a, (dmap_minRes Δ 0 a).trans ha⟩, fun ⟨a, ha⟩ => ⟨a, (dmap_minRes Δ 0 a).symm.trans ha⟩⟩)
  · have e2 : (minRes (K := K) Δ).dmap i f = 0 ↔ f ∈ (stage (K := K) Δ (i + 1)).M := by
      rw [dmap_minRes]
      exact Iff.rfl
    exact e2.trans ((mem_range_combo (stage (K := K) Δ (i + 1)) f).trans
      ⟨fun ⟨a, ha⟩ => ⟨a, (dmap_minRes Δ (i + 1) a).trans ha⟩,
        fun ⟨a, ha⟩ => ⟨a, (dmap_minRes Δ (i + 1) a).symm.trans ha⟩⟩)
  · exact (stage (K := K) Δ i).inm _ ((gG_spec (stage (K := K) Δ i)).1 c).1 b

end Ex

/-- **Existence**, proved. -/
theorem exist : EXIST := fun K _ V _ _ _ Δ => ⟨Ex.minRes Δ, Ex.minRes_res Δ⟩

theorem unitProof_P1MINRES : UNIT_P1MINRES := ⟨minres, c63min, tormin, exist⟩

end P1MINRES
