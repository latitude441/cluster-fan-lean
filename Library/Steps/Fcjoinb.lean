/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fangapb
public import Library.Steps.Rothty
public import Library.Steps.Linkd
public import Library.Steps.Linkc
public import Library.Steps.Linkb
public import Library.Steps.Redranks
public import Library.Steps.Fanexb
public import Library.Steps.Exa3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FCJOINB

section
open F1 F16 F18 ROTCM
open scoped ContinuousMap
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- For the orbit complex `K` and a face `A` with `m` atoms, `m ≤ s`, and the link of `A` is homotopy equivalent to a wedge of spheres of dimension `s - m - 1`; their number is the rank of `H_(s-m-1)(lk_K A; ℤ)`.

Source. The last sentence of Corollary 9.3 of the paper on the doubled cluster fan.

Hand proof. The orbit complex K is one of the two complementary induced subcomplexes of a triangulated sphere: the
invariant part of the doubled cluster fan has dimension 2s, and its rays split into two classes of which each induces
K. An earlier theorem on such complementary parts says that each link in K has the homotopy type of a wedge of spheres
of its top dimension. By COR78 the link of a face with m vertices is pure of dimension s - m - 1 and its homology lies
in that degree, so the number of spheres is the rank of that homology, which is the absolute value of the reduced
Euler characteristic of the link.

Fidelity. Same as the last sentence of the printed corollary; the number s is an integer with s = dim K + 1.
-/
def LINKWEDGE : Prop :=
  ∀ (Q : CoxFactor) (H : Set (ℤ × Q.G)) (s : ℤ), s = dim (orbitS (cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) + 1 →
    ∀ A ∈ orbitS (cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H), (A.card : ℤ) ≤ s ∧
      Nonempty (P7C55S.Realization (link (orbitS (cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) A) ≃ₕ
        P7C55S.SphereWedge (s - A.card - 1) (Module.finrank ℤ (homology (link (orbitS (cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) A) (s - A.card - 1))))

end

section
open Classical LINKG LINKC

/-- `h` is the map on the top homology `H_(n-1)(X; ℤ)` that the vertex map `T` induces: -/
def Induced {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℕ) (T : V → V) (h : F1.homology X ((n : ℤ) - 1) ≃ₗ[ℤ] F1.homology X ((n : ℤ) - 1)) : Prop :=
  ∀ z : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), ∃ z' : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)),
    z'.1 = (fun s => pushX X n T (ex z.1) s.1) ∧ h (Submodule.Quotient.mk z) = Submodule.Quotient.mk z'

end

section
open F1 F16 F74 Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder LINKB.xiOrd

section Cpf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

/-- `Λ_K(x, z)` for `K = CPF(W)`. -/
noncomputable def Lam (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (x z : Finset (CPFVtx B) → ℤ) : ℤ :=
  VX (Fintype.card B) β XiVtx.mk (xiRay χ k) (cpf cs χ) (Xi cs χ ω k) x z

/-- `T_* x` for a vertex map `T` of `CPF(W)` -/
noncomputable def psh (cs : CoxeterSystem M W) (χ : Bicolouring cs) (T : CPFVtx B → CPFVtx B) (x : Finset (CPFVtx B) → ℤ) : Finset (CPFVtx B) → ℤ := pushX (cpf cs χ) (Fintype.card B) T x

end Cpf

/-- The bilinear form for `K = CPF(W)`, `s = n ≥ 1`: the form `Λ_K` is the printed signed count for each point `q` in general position; it is perfect in both variables; `Λ(x, z) = (-1)^n Λ(R z, x)`; `Λ(w x, w z) = Λ(x, z)`; `Λ(S_1 x, S_2 z) = (-1)^n Λ(x, z)`. The conjugation acts on the first copy by `S_1` and on the second copy by `S_2`.

Source. Proposition 9.9 of the paper on the doubled cluster fan, for K = CPF(W).

Hand proof. Here s = n. The doubled cluster fan has the rays rho_1(v) and rho_2(v), and each of the two classes
induces CPF(W). For two cycles x and z put Lambda(x, z) = the signed number of pairs of facets (sigma, tau) whose
cone, rho_1(sigma) with rho_2(tau), contains a generic vector q, weighted by the coefficients. This number does not
depend on q, because x and z are cycles. The form is perfect in both variables: for each facet tau the link of the
cone rho_2(tau) in the fan is a cycle of the first copy, and with these cycles each linear function on the group of
cycles is represented, by exactly one cycle. (2) Multiplication by zeta has positive determinant and sends rho_1(v) to
rho_2(v) and rho_2(v) to rho_1(R v). It thus exchanges the two copies; the exchange of two blocks of n vectors gives
the sign (-1)^n, so Lambda(x, z) = (-1)^n Lambda(R z, x). (3) An element w of W acts on the complexification of V with
determinant det(w)^2 > 0 and keeps both copies, so Lambda is invariant under W. Conjugation has determinant (-1)^n and
acts as S_1 on the first copy and as S_2 on the second; this gives the formula for the reflections.

Fidelity. Only K = CPF(W), with all three parts of the proposition. The cycles are integer functions on the facets;
their values on other sets play no role.
-/
def LINKCPF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 1 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
    (∀ v ∈ verts (cpf cs χ), (Sx χ v ∈ verts (cpf cs χ) ∧ xiRay χ k ⟨false, Sx χ v⟩ = FANZETA.conj (xiRay χ k ⟨false, v⟩)) ∧
      (SRx χ v ∈ verts (cpf cs χ) ∧ xiRay χ k ⟨true, SRx χ v⟩ = FANZETA.conj (xiRay χ k ⟨true, v⟩))) ∧
    ∀ β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)),
      (∀ l : LinearMap.ker (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)) →ₗ[ℤ] ℤ,
        (∃ x, CycX (cpf cs χ) (Fintype.card B) x ∧ (∀ z (hz : CycX (cpf cs χ) (Fintype.card B) z), Lam cs χ ω k β x z = l ⟨fun s => z s.1, hz⟩) ∧
          ∀ y, CycX (cpf cs χ) (Fintype.card B) y → (∀ z (hz : CycX (cpf cs χ) (Fintype.card B) z), Lam cs χ ω k β y z = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ topX (cpf cs χ) (Fintype.card B), y s = x s) ∧
        ∃ x, CycX (cpf cs χ) (Fintype.card B) x ∧ (∀ z (hz : CycX (cpf cs χ) (Fintype.card B) z), Lam cs χ ω k β z x = l ⟨fun s => z s.1, hz⟩) ∧
          ∀ y, CycX (cpf cs χ) (Fintype.card B) y → (∀ z (hz : CycX (cpf cs χ) (Fintype.card B) z), Lam cs χ ω k β z y = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ topX (cpf cs χ) (Fintype.card B), y s = x s) ∧
      ∀ x z, CycX (cpf cs χ) (Fintype.card B) x → CycX (cpf cs χ) (Fintype.card B) z →
        ((∃ q, Gen (Fintype.card B) (xiRay χ k) (AX XiVtx.mk (cpf cs χ) false ∪ AX XiVtx.mk (cpf cs χ) true) q) ∧
          ∀ q, Gen (Fintype.card B) (xiRay χ k) (AX XiVtx.mk (cpf cs χ) false ∪ AX XiVtx.mk (cpf cs χ) true) q → Lam cs χ ω k β x z =
            ∑ s ∈ topX (cpf cs χ) (Fintype.card B), ∑ t ∈ topX (cpf cs χ) (Fintype.card B), if Hit (Fintype.card B) (xiRay χ k) q (s.image (XiVtx.mk false)) (t.image (XiVtx.mk true)) then
              (-1) ^ Fintype.card B * sgJ β (xiRay χ k) (s.image (XiVtx.mk false)) (t.image (XiVtx.mk true)) * x s * z t else 0) ∧
        (CycX (cpf cs χ) (Fintype.card B) (psh cs χ (Rx χ) z) ∧ Lam cs χ ω k β x z = (-1) ^ Fintype.card B * Lam cs χ ω k β (psh cs χ (Rx χ) z) x) ∧
        (∀ w : W, CycX (cpf cs χ) (Fintype.card B) (psh cs χ (act cs w) x) ∧ Lam cs χ ω k β (psh cs χ (act cs w) x) (psh cs χ (act cs w) z) = Lam cs χ ω k β x z) ∧
        CycX (cpf cs χ) (Fintype.card B) (psh cs χ (Sx χ) x) ∧ CycX (cpf cs χ) (Fintype.card B) (psh cs χ (SRx χ) z) ∧
          Lam cs χ ω k β (psh cs χ (Sx χ) x) (psh cs χ (SRx χ) z) = (-1) ^ Fintype.card B * Lam cs χ ω k β x z

/-- `H_(n-2)(K; ℤ) = 0`, the evaluation is an isomorphism `H^(n-1)(K; ℤ) ≅ Hom(H_(n-1)(K; ℤ), ℤ)`, and `Λ_K` gives an isomorphism `D` from the top homology group onto the top cohomology group. `D` commutes with `W`, and `D S_1 = (-1)^n S_2 D`. -/
def TOPISO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 1 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    Subsingleton (homology (cpf cs χ) ((Fintype.card B : ℤ) - 2)) ∧
    ∃ ev : cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] Module.Dual ℤ (homology (cpf cs χ) ((Fintype.card B : ℤ) - 1)),
      (∀ φ z, ev (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) = φ.1 z.1) ∧
      ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)),
        ∃ D : homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          (∀ x z, ev (D (Submodule.Quotient.mk x)) (Submodule.Quotient.mk z) = Lam cs χ ω k β (ex x.1) (ex z.1)) ∧
          (∀ w : W, ∃ (h : homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] homology (cpf cs χ) ((Fintype.card B : ℤ) - 1)) (c : cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1)), Induced (cpf cs χ) (Fintype.card B) (act cs w) h ∧ (∀ a y, ev (c a) (h y) = ev a y) ∧ ∀ y, D (h y) = c (D y)) ∧
          ∃ (h₁ h₂ : homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] homology (cpf cs χ) ((Fintype.card B : ℤ) - 1)) (c₁ c₂ : cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1)), Induced (cpf cs χ) (Fintype.card B) (Sx χ) h₁ ∧ Induced (cpf cs χ) (Fintype.card B) (SRx χ) h₂ ∧
            (∀ a y, ev (c₁ a) (h₁ y) = ev a y) ∧ (∀ a y, ev (c₂ a) (h₂ y) = ev a y) ∧ ∀ y, D (h₁ y) = (-1 : ℤ) ^ Fintype.card B • c₂ (D y)

end

section
open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1 Classical LINKG LINKC
attribute [local instance] FUSS.FussVtx.linearOrder LINKC.copOrd

section Fuss
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `Λ_K(x, z)` for `K = CPF^(m)(W)` -/
noncomputable def LamF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B))))
    (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (x z : Finset (FussVtx B) → ℤ) : ℤ :=
  VX (Fintype.card B) β Cop.mk (rr χ m) (cpfL cs χ m) Φ x z

/-- `T_* x` for a vertex map `T` of `CPF^(m)(W)` -/
noncomputable def pshF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (T : FussVtx B → FussVtx B) (x : Finset (FussVtx B) → ℤ) : Finset (FussVtx B) → ℤ := pushX (cpfL cs χ m) (Fintype.card B) T x
end Fuss

/-- the three parts of the proposition for `K = CPF^(m)(W)`, `n ≥ 2`, `m ≥ 2`, `s = n`, with the vectors `ρ_1(v)`, `ρ_2(v)` of the Fuss fan and the maps `R`, `S_1`, `S_2` of the Fuss complex; a face has at most `n` vertices. -/
def LINKFUSS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃ Φ, IsFussFan cs χ m Φ ∧ ConjInv χ m Φ ∧ ∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) ∧
    (∀ s ∈ cpfL cs χ m, s.card ≤ Fintype.card B) ∧
    ∀ Φ, IsFussFan cs χ m Φ → ConjInv χ m Φ → (∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) → ∀ β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)),
      (∀ l : LinearMap.ker (F1.bd (cpfL cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)) →ₗ[ℤ] ℤ,
        (∃ x, CycX (cpfL cs χ m) (Fintype.card B) x ∧ (∀ z (hz : CycX (cpfL cs χ m) (Fintype.card B) z), LamF cs χ m Φ β x z = l ⟨fun s => z s.1, hz⟩) ∧
          ∀ y, CycX (cpfL cs χ m) (Fintype.card B) y → (∀ z (hz : CycX (cpfL cs χ m) (Fintype.card B) z), LamF cs χ m Φ β y z = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ topX (cpfL cs χ m) (Fintype.card B), y s = x s) ∧
        ∃ x, CycX (cpfL cs χ m) (Fintype.card B) x ∧ (∀ z (hz : CycX (cpfL cs χ m) (Fintype.card B) z), LamF cs χ m Φ β z x = l ⟨fun s => z s.1, hz⟩) ∧
          ∀ y, CycX (cpfL cs χ m) (Fintype.card B) y → (∀ z (hz : CycX (cpfL cs χ m) (Fintype.card B) z), LamF cs χ m Φ β z y = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ topX (cpfL cs χ m) (Fintype.card B), y s = x s) ∧
      ∀ x z, CycX (cpfL cs χ m) (Fintype.card B) x → CycX (cpfL cs χ m) (Fintype.card B) z →
        ((∃ q, Gen (Fintype.card B) (rr χ m) (AX Cop.mk (cpfL cs χ m) false ∪ AX Cop.mk (cpfL cs χ m) true) q) ∧
          ∀ q, Gen (Fintype.card B) (rr χ m) (AX Cop.mk (cpfL cs χ m) false ∪ AX Cop.mk (cpfL cs χ m) true) q → LamF cs χ m Φ β x z =
            ∑ s ∈ topX (cpfL cs χ m) (Fintype.card B), ∑ t ∈ topX (cpfL cs χ m) (Fintype.card B), if Hit (Fintype.card B) (rr χ m) q (s.image (Cop.mk false)) (t.image (Cop.mk true)) then
              (-1) ^ Fintype.card B * sgJ β (rr χ m) (s.image (Cop.mk false)) (t.image (Cop.mk true)) * x s * z t else 0) ∧
        (CycX (cpfL cs χ m) (Fintype.card B) (pshF cs χ m (RL χ m) z) ∧ LamF cs χ m Φ β x z = (-1) ^ Fintype.card B * LamF cs χ m Φ β (pshF cs χ m (RL χ m) z) x) ∧
        (∀ w : W, CycX (cpfL cs χ m) (Fintype.card B) (pshF cs χ m (fuAct cs w) x) ∧ LamF cs χ m Φ β (pshF cs χ m (fuAct cs w) x) (pshF cs χ m (fuAct cs w) z) = LamF cs χ m Φ β x z) ∧
        CycX (cpfL cs χ m) (Fintype.card B) (pshF cs χ m (S12 χ m false) x) ∧ CycX (cpfL cs χ m) (Fintype.card B) (pshF cs χ m (S12 χ m true) z) ∧
          LamF cs χ m Φ β (pshF cs χ m (S12 χ m false) x) (pshF cs χ m (S12 χ m true) z) = (-1) ^ Fintype.card B * LamF cs χ m Φ β x z

end

section
open F1 F16 F74 Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder LINKB.xiOrd

/-- A remark, not a printed claim: there is a system of rank 1 with its data, and the law with the two reflections in the other order, `Λ(S_2 x, S_1 z) = (-1)^n Λ(x, z)`, is false for every irreducible `W` of rank 1. So `D` carries `S_1` to `(-1)^n S_2`, but it does not carry `S_2` to `(-1)^n S_1`. -/
def OTHERWAY : Prop :=
  (∃ (cs : CoxeterSystem (CoxeterMatrix.A 1) (Equiv.Perm (Fin 2))) (χ : Bicolouring cs) (ω : Fin 1 → Fin 1 →₀ ℝ) (k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
    IsIrreducible (CoxeterMatrix.A 1) ∧ Fintype.card (Fin 1) = 1 ∧ IsFundamentalWeights (CoxeterMatrix.A 1) ω ∧ IsDecoration cs χ k) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 1 → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)),
      ∃ x z, CycX (cpf cs χ) (Fintype.card B) x ∧ CycX (cpf cs χ) (Fintype.card B) z ∧
        Lam cs χ ω k β (psh cs χ (SRx χ) x) (psh cs χ (Sx χ) z) ≠ (-1) ^ Fintype.card B * Lam cs χ ω k β x z

theorem ex1 : ∃ (cs : CoxeterSystem (CoxeterMatrix.A 1) (Equiv.Perm (Fin 2))) (χ : Bicolouring cs) (ω : Fin 1 → Fin 1 →₀ ℝ) (k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
    IsIrreducible (CoxeterMatrix.A 1) ∧ Fintype.card (Fin 1) = 1 ∧ IsFundamentalWeights (CoxeterMatrix.A 1) ω ∧ IsDecoration cs χ k := by
  have hM : IsIrreducible (CoxeterMatrix.A 1) := FANEXB.irr1
  let cs := B3Address.standardSystem 1
  let χ : Bicolouring cs := ⟨fun _ => false, fun i j _ => by rw [Subsingleton.elim i j]; exact Commute.refl _⟩
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ cs hM χ
  exact ⟨cs, χ, ω, k, hM, Fintype.card_fin 1, hω, hk⟩

end

/-- all clauses. -/
def UNIT_FCJOINB : Prop := LINKWEDGE ∧ LINKCPF ∧ TOPISO ∧ LINKFUSS ∧ OTHERWAY

end FCJOINB

namespace FCJOINB

section
open F1 F16 F18 ROTCM
open scoped ContinuousMap
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem linkwedge : LINKWEDGE := by
  intro Q H s hs A hA
  obtain ⟨hs', hC⟩ := FANGAPB.cor78_proof Q H s hs
  refine ⟨(hC A hA).1, ?_⟩
  rw [FANGAPB.K_gen] at hA ⊢
  obtain ⟨h2, n, hn⟩ := ROTLINKS.links_proof Q (FANGAPB.np Q '' H) A hA
  have hL := ((ROTHTY.lw_rows Q (FANGAPB.np Q '' H)).1 A hA).2.2
  rw [FANGAPB.EH_eq] at hs'
  have e : ((Module.finrank ℂ (ROTHOM.EC Q.chi (FANGAPB.np Q '' H)) - A.card : ℕ) : ℤ) - 1 = s - A.card - 1 := by rw [hs']; push_cast [h2]; ring
  obtain ⟨-, h3, ⟨-, -, h4⟩, -⟩ := hn
  rw [e] at h4
  rw [h4]
  rw [h3, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, ← hs'] at hL
  exact hL

end

section
open Classical LINKG LINKC

section Gen
variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]
  {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

theorem push_cg (R : V → V) {x y : Finset V → ℤ} (h : ∀ s ∈ topX X n, x s = y s) (s : Finset V) : pushX X n R x s = pushX X n R y s := by
  unfold pushX; exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_filter.1 ht).1]

theorem VX_equi (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (hρ : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C)) (g : U →ₗ[ℝ] U) (hg : Function.Injective g) (γ : C → C)
    (T : Bool → V → V) (hγ : ∀ b v, γ (mk b v) = mk b (T b v)) (hr : ∀ b, ∀ v ∈ X.biUnion id, ρ (mk b (T b v)) = g (ρ (mk b v))) (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ)
    (ε : ℤ) (hε : (SignType.sign (LinearMap.det g) : ℤ) = ε) (hε2 : ε * ε = 1) {x z : Finset V → ℤ} (hx : CycX X n x) (hz : CycX X n z) :
    CycX X n (pushX X n (T false) x) ∧ CycX X n (pushX X n (T true) z) ∧ VX n β mk ρ X Φ (pushX X n (T false) x) (pushX X n (T true) z) = ε * VX n β mk ρ X Φ x z := by
  have I := iso (β := β) hn H
  obtain ⟨T1, T2, h1, h2, -⟩ := trace_law hn H hρ g hg γ T hγ hr hΦ ε hε hε2 β
  have cy : ∀ (R : V → V) (L : ZX X n →ₗ[ℤ] ZX X n), (∀ z s, (L z).1 s = pushX X n R (ex z.1) s.1) → ∀ z, CycX X n z → CycX X n (pushX X n R z) := by
    intro R L hL z hz
    have h3 := (L ⟨fun s => z s.1, hz⟩).2
    have h4 : (fun s : F1.faces X ((n : ℤ) - 1) => pushX X n R z s.1) = (L ⟨fun s => z s.1, hz⟩).1 := by
      funext s
      rw [hL]
      refine push_cg (n := n) R (fun t ht => ?_) s.1
      unfold ex; rw [dif_pos ht]
    unfold CycX
    rw [h4]
    exact h3
  have c1 := cy _ T1 h1 x hx
  have c2 := cy _ T2 h2 z hz
  refine ⟨c1, c2, ?_⟩
  obtain ⟨φ, hφ⟩ := I.2.1 x hx
  have hin : ∀ b, ∀ v ∈ X.biUnion id, mk b v ∈ AX mk X false ∪ AX mk X true := fun b v hv => by
    cases b
    · exact Finset.mem_union_left _ ((mem_AX H).2 ⟨rfl, hv⟩)
    · exact Finset.mem_union_right _ ((mem_AX H).2 ⟨rfl, hv⟩)
  have hX : ∀ b, ∀ s ∈ X, s.image (T b) ∈ X := fun b s hs => by
    rw [← H.face b]
    have h1 := hΦ _ ((H.face b s).2 hs)
    rw [Finset.image_image] at h1 ⊢
    rwa [show (mk b ∘ T b) = (γ ∘ mk b) from funext fun v => (hγ b v).symm]
  have hTi : ∀ b, Set.InjOn (T b) (X.biUnion id : Finset V) := fun b v hv w hw h => by
    have h1 : g (ρ (mk b v)) = g (ρ (mk b w)) := by rw [← hr b v hv, ← hr b w hw, h]
    exact (H.mono b).injective (hρ (hin b v hv) (hin b w hw) (hg h1))
  have e1 : ∀ s ∈ topX X n, pushX X n (T false) x s = PhiX n β mk ρ X Φ (fun t => ε * pushX X n (T true) φ t) s := fun s hs => by
    have h3 := equi (β := β) H hρ g hg γ T hγ hr hΦ φ hs
    have h4 : PhiX n β mk ρ X Φ (fun t => ε * pushX X n (T true) φ t) s = ε * PhiX n β mk ρ X Φ (pushX X n (T true) φ) s := by
      unfold PhiX; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [h4, h3, hε, ← mul_assoc, hε2, one_mul]
    exact push_cg _ hφ s
  have hinj : Set.InjOn (fun s : Finset V => s.image (T true)) (topX X n) := Finset.card_image_iff.1 (by rw [top_surj (n := n) (hTi true) (hX true)])
  rw [VX_congr H e1 fun _ _ => rfl, VX_phi hn H _ c2, VX_congr H hφ fun _ _ => rfl, VX_phi hn H _ hz]
  have e2 : ∑ s ∈ topX X n, ε * pushX X n (T true) φ s * pushX X n (T true) z s = ε * ∑ s ∈ topX X n, φ s * z s := by
    conv_lhs => rw [← top_surj (n := n) (hTi true) (hX true)]
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    beta_reduce
    rw [push_image (hTi true) _ ht, push_image (hTi true) _ ht]
    linear_combination (ε * φ t * z t) * vs_sq (T true) t
  rw [e2]; ring

theorem swapC (H : TwoCopies n mk ρ X Φ) : TwoCopies n (fun b => mk (!b)) ρ X Φ :=
  ⟨H.fan, fun b => H.face _, H.card, fun b => H.mono _, fun v w h => H.ne w v h.symm, fun a => by obtain ⟨b, v, h⟩ := H.all a; exact ⟨!b, v, by rw [h, Bool.not_not]⟩⟩

theorem VX_swap (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) {x z : Finset V → ℤ} (hx : CycX X n x) (hz : CycX X n z) :
    VX n β mk ρ X Φ x z = (-1) ^ n * VX n β (fun b => mk (!b)) ρ X Φ z x := by
  have H2 := twoClass (β := β) H
  have H' := swapC H
  have ht : ∀ (b : Bool) z, CycX X n z → IsTop Φ (AX mk X b) n (lfX mk z) := fun b z hz => (cyc_iff (β := β) H b (lfX mk z)).2 (by simp only [lfX_mk H]; exact hz)
  have h := (unitProof_LINKG U C n hn β ρ Φ _ _ H2).2.2.2.2.2.2 (lfX mk x) (lfX mk z) (ht _ _ hx) (ht _ _ hz)
  unfold VX
  rw [h]
  congr 1
  refine lk_cg ?_ ?_
  · rw [tp_eq H]; rw [Finset.forall_mem_image]; intro s hs
    exact (lfX_mk H z true s).trans (lfX_mk H' z false s).symm
  · rw [tp_eq H]; rw [Finset.forall_mem_image]; intro s hs
    exact (lfX_mk H x false s).trans (lfX_mk H' x true s).symm

theorem VX_perfect2 (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (l : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2)) →ₗ[ℤ] ℤ) :
    ∃ x, CycX X n x ∧ (∀ (z : Finset V → ℤ) (hz : CycX X n z), VX n β mk ρ X Φ z x = l ⟨fun s => z s.1, hz⟩) ∧
      ∀ y, CycX X n y → (∀ (z : Finset V → ℤ) (hz : CycX X n z), VX n β mk ρ X Φ z y = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ topX X n, y s = x s := by
  have hsq : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨x, hx, h1, h2⟩ := VX_perfect (β := β) hn (swapC H) (((-1 : ℤ) ^ n) • l)
  refine ⟨x, hx, fun z hz => ?_, fun y hy hyl => h2 y hy fun z hz => ?_⟩
  · rw [VX_swap hn H hz hx, h1 z hz, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hsq, one_mul]
  · rw [LinearMap.smul_apply, smul_eq_mul, ← hyl z hz, VX_swap hn H hz hy, ← mul_assoc, hsq, one_mul]

/-- the count from each point in general position is the form -/
theorem VX_count (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) {x z : Finset V → ℤ} (hx : CycX X n x) (hz : CycX X n z) :
    (∃ q, Gen n ρ (AX mk X false ∪ AX mk X true) q) ∧ ∀ q, Gen n ρ (AX mk X false ∪ AX mk X true) q →
      VX n β mk ρ X Φ x z = ∑ s ∈ topX X n, ∑ t ∈ topX X n, if Hit n ρ q (s.image (mk false)) (t.image (mk true)) then
        (-1) ^ n * sgJ β ρ (s.image (mk false)) (t.image (mk true)) * x s * z t else 0 := by
  have H2 := twoClass (β := β) H
  have ht : ∀ (b : Bool) z, CycX X n z → IsTop Φ (AX mk X b) n (lfX mk z) := fun b z hz => (cyc_iff (β := β) H b (lfX mk z)).2 (by simp only [lfX_mk H]; exact hz)
  obtain ⟨h1, h2⟩ := (unitProof_LINKG U C n hn β ρ Φ _ _ H2).1
  refine ⟨h1, fun q hq => ?_⟩
  unfold VX
  rw [← h2 _ _ (ht false x hx) (ht true z hz) q hq]
  unfold lkAt
  rw [sum_tp H]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_tp H]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lfX_mk H, lfX_mk H]
end Gen

end

section
open Classical LINKG LINKC

section Gen
variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]
  {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

theorem kerEq (X : Finset (Finset V)) (n : ℕ) (j : ℤ) (hj : j = (n : ℤ) - 2) : LinearMap.ker (F1.bd X ((n : ℤ) - 1) j) = ZX X n := by subst hj; rfl

/-- the cocycle `φ` is zero on the cycles exactly if it is a coboundary -/
theorem cob_iff (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (β : Module.Basis (Fin (n + n)) ℝ U) (φ : F1.Cochains X ((n : ℤ) - 1)) :
    (∀ z ∈ ZX X n, φ z = 0) ↔ φ ∈ LinearMap.range (F1.cobd X ((n : ℤ) - 1 - 1) ((n : ℤ) - 1)) := by
  have hj : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
  have hc := isComplex H
  constructor
  · intro h
    let f : Finset V → ℤ := fun s => if hs : s ∈ topX X n then φ (Pi.single (⟨s, hs⟩ : F1.faces X ((n : ℤ) - 1)) 1) else 0
    have hf : ∀ c : F1.Chains X ((n : ℤ) - 1), φ c = ∑ s ∈ topX X n, f s * ex c s := by
      intro c
      rw [LinearMap.pi_apply_eq_sum_univ φ c]
      refine Eq.trans ?_ (Finset.sum_coe_sort (topX X n) (fun s => f s * ex c s))
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : f s.1 = φ (Pi.single s 1) := dif_pos s.2
      have h2 : ex c s.1 = c s := ex_at c s
      rw [h1, h2, smul_eq_mul, mul_comm]
      congr 2
      funext j; by_cases hsj : s = j
      · subst hsj; simp
      · rw [if_neg hsj, Pi.single_eq_of_ne (Ne.symm hsj)]
    have h1 : ∀ z, CycX X n z → VX n β mk ρ X Φ (PhiX n β mk ρ X Φ f) z = 0 := fun z hz => by
      have h2 := h (fun s => z s.1) hz
      rw [hf] at h2
      rw [VX_phi hn H f hz]
      have h3 : ∑ s ∈ topX X n, f s * z s = 0 := by
        rw [← h2]
        refine Finset.sum_congr rfl fun s hs => ?_
        unfold ex; rw [dif_pos hs]
      rw [h3, mul_zero]
    have I := iso (β := β) hn H
    obtain ⟨x, hx, h4, h5⟩ := VX_perfect (β := β) hn H 0
    have c0 : CycX X n (fun _ => 0) := (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2)).map_zero
    have v0 : ∀ z, CycX X n z → VX n β mk ρ X Φ (fun _ => 0) z = 0 := fun z hz => by
      have p0 : (fun _ => 0 : Finset V → ℤ) = PhiX n β mk ρ X Φ (fun _ => 0) := by funext s; unfold PhiX; simp
      rw [p0, VX_phi hn H _ hz]; simp
    have h6 : ∀ s ∈ topX X n, PhiX n β mk ρ X Φ f s = 0 := fun s hs => by
      rw [h5 _ (I.1 f) (fun z hz => (h1 z hz).trans rfl) s hs, ← h5 _ c0 (fun z hz => (v0 z hz).trans rfl) s hs]
    obtain ⟨η, hη⟩ := (I.2.2 f).1 h6
    let θ : F1.Cochains X ((n : ℤ) - 1 - 1) := ∑ t : F1.faces X ((n : ℤ) - 1 - 1), η t.1 • LinearMap.proj t
    refine ⟨θ, ?_⟩
    refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
    show θ (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) (Pi.single s 1)) = φ (Pi.single s 1)
    have e1' : f s.1 = φ (Pi.single s 1) := dif_pos s.2
    have e1 : φ (Pi.single s 1) = f s.1 := e1'.symm
    rw [e1, hη s.1 s.2]
    have e2 : ∀ t, F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) (Pi.single s 1) t = ∑ v ∈ s.1, if s.1.erase v = t.1 then F1.sign s.1 v else 0 := fun t => by
      show (F1.bdMatrix X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)).mulVec (Pi.single s 1) t = _
      rw [Matrix.mulVec_single_one]; rfl
    have e3 : ∀ c, θ c = ∑ t : F1.faces X ((n : ℤ) - 1 - 1), η t.1 * c t := fun c => by simp [θ, LinearMap.sum_apply]
    rw [e3]
    simp only [e2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hm : s.1.erase v ∈ F1.faces X ((n : ℤ) - 1 - 1) := by
      obtain ⟨a, b⟩ := mem_topX.1 s.2
      refine Finset.mem_filter.2 ⟨hc.2 _ a _ (Finset.erase_subset _ _), ?_⟩
      have := Finset.card_erase_add_one hv
      omega
    rw [Finset.sum_eq_single (⟨s.1.erase v, hm⟩ : F1.faces X ((n : ℤ) - 1 - 1))]
    · rw [if_pos rfl]; ring
    · intro t _ ht
      rw [if_neg fun h => ht (Subtype.ext h.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨θ, rfl⟩ z hz
    rw [← kerEq X n _ hj, LinearMap.mem_ker] at hz
    show θ (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) z) = 0
    rw [hz, map_zero]

theorem no_faces (H : TwoCopies n mk ρ X Φ) : IsEmpty (F1.faces X ((n : ℤ) - 1 + 1)) := ⟨fun s => by
  have h1 := H.card _ (Finset.mem_filter.1 s.2).1
  have h2 := (Finset.mem_filter.1 s.2).2
  omega⟩

theorem hbot (H : TwoCopies n mk ρ X Φ) : (LinearMap.range (F1.bd X ((n : ℤ) - 1 + 1) ((n : ℤ) - 1))).comap (LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1))).subtype = ⊥ := by
  haveI := no_faces H
  rw [eq_bot_iff]
  rintro z ⟨c, hc⟩
  have : c = 0 := Subsingleton.elim _ _
  rw [this, map_zero] at hc
  exact (Submodule.mem_bot ℤ).2 (Subtype.ext hc.symm)

/-- every cochain is a cocycle -/
theorem cocyc (H : TwoCopies n mk ρ X Φ) (φ : F1.Cochains X ((n : ℤ) - 1)) : φ ∈ LinearMap.ker (F1.cobd X ((n : ℤ) - 1) ((n : ℤ) - 1 + 1)) := by
  haveI := no_faces H
  rw [LinearMap.mem_ker]
  exact LinearMap.ext fun c => by
    show φ (F1.bd X ((n : ℤ) - 1 + 1) ((n : ℤ) - 1) c) = 0
    rw [show c = 0 from Subsingleton.elim _ _, map_zero, map_zero]

/-- **the evaluation** `H^(n-1) ≅ Hom(H_(n-1), ℤ)` -/
theorem ev_ex (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (β : Module.Basis (Fin (n + n)) ℝ U) :
    ∃ ev : F1.cohomology X ((n : ℤ) - 1) ≃ₗ[ℤ] Module.Dual ℤ (F1.homology X ((n : ℤ) - 1)), ∀ (φ : LinearMap.ker (F1.cobd X ((n : ℤ) - 1) ((n : ℤ) - 1 + 1)))
      (z : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1))), ev (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) = φ.1 z.1 := by
  have hj : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
  let e1 : LinearMap.ker (F1.cobd X ((n : ℤ) - 1) ((n : ℤ) - 1 + 1)) →ₗ[ℤ] Module.Dual ℤ (LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1))) :=
    { toFun := fun φ => φ.1.comp (Submodule.subtype _), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hk : ∀ φ, φ ∈ (LinearMap.range (F1.cobd X ((n : ℤ) - 1 - 1) ((n : ℤ) - 1))).comap (LinearMap.ker (F1.cobd X ((n : ℤ) - 1) ((n : ℤ) - 1 + 1))).subtype ↔ e1 φ = 0 := fun φ => by
    rw [Submodule.mem_comap, Submodule.subtype_apply, ← cob_iff hn H β]
    constructor
    · intro h; exact LinearMap.ext fun z => h z.1 (by rw [← kerEq X n _ hj]; exact z.2)
    · intro h z hz; exact LinearMap.congr_fun h ⟨z, by rw [kerEq X n _ hj]; exact hz⟩
  let q := Submodule.quotEquivOfEqBot _ (hbot H)
  let f : F1.cohomology X ((n : ℤ) - 1) →ₗ[ℤ] Module.Dual ℤ (LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1))) := Submodule.liftQ _ e1 fun φ hφ => (hk φ).1 hφ
  have hf : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c
      induction c using Submodule.Quotient.induction_on with
      | _ φ => intro h; exact (Submodule.Quotient.mk_eq_zero _).2 ((hk φ).2 h)
    · intro l
      obtain ⟨L, hL⟩ := extend_fun _ l
      exact ⟨Submodule.Quotient.mk ⟨L, cocyc H L⟩, LinearMap.ext fun z => hL z⟩
  refine ⟨(LinearEquiv.ofBijective f hf).trans q.dualMap, fun φ z => ?_⟩
  show f (Submodule.Quotient.mk φ) (q (Submodule.Quotient.mk z)) = _
  have : q (Submodule.Quotient.mk z) = z := Submodule.quotEquivOfEqBot_apply_mk _ _ _
  rw [this]; rfl

/-- the form is bilinear -/
theorem VX_bil (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (β : Module.Basis (Fin (n + n)) ℝ U) : ∃ K : Finset V → Finset V → ℤ, ∀ x z, CycX X n x → CycX X n z →
    VX n β mk ρ X Φ x z = ∑ s ∈ topX X n, ∑ t ∈ topX X n, K s t * x s * z t := by
  have c0 : CycX X n (fun _ => 0) := (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2)).map_zero
  obtain ⟨⟨q, hq⟩, -⟩ := VX_count (β := β) hn H c0 c0
  refine ⟨fun s t => if Hit n ρ q (s.image (mk false)) (t.image (mk true)) then (-1) ^ n * sgJ β ρ (s.image (mk false)) (t.image (mk true)) else 0, fun x z hx hz => ?_⟩
  rw [(VX_count (β := β) hn H hx hz).2 q hq]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by beta_reduce; split_ifs <;> ring

/-- **the isomorphism of the top homology onto the top cohomology that the form gives** -/
theorem D_ex (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (β : Module.Basis (Fin (n + n)) ℝ U) :
    ∃ E : F1.homology X ((n : ℤ) - 1) ≃ₗ[ℤ] Module.Dual ℤ (F1.homology X ((n : ℤ) - 1)),
      ∀ x z : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), E (Submodule.Quotient.mk x) (Submodule.Quotient.mk z) = VX n β mk ρ X Φ (ex x.1) (ex z.1) := by
  have hj : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
  obtain ⟨K, hK⟩ := VX_bil hn H β
  have hcy : ∀ x : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), CycX X n (ex x.1) := fun x => (ex_cyc x.1).2 (by rw [← kerEq X n _ hj]; exact x.2)
  let A : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)) →ₗ[ℤ] Module.Dual ℤ (LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1))) :=
    LinearMap.mk₂ ℤ (fun x z => ∑ s : F1.faces X ((n : ℤ) - 1), ∑ t : F1.faces X ((n : ℤ) - 1), K s.1 t.1 * x.1 s * z.1 t)
      (fun x y z => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by show K s.1 t.1 * (x.1 s + y.1 s) * z.1 t = _; ring)
      (fun c x z => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by show K s.1 t.1 * (c * x.1 s) * z.1 t = _; ring)
      (fun z x y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by show K s.1 t.1 * z.1 s * (x.1 t + y.1 t) = _; ring)
      (fun c z x => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by show K s.1 t.1 * z.1 s * (c * x.1 t) = _; ring)
  have hA : ∀ x z, A x z = VX n β mk ρ X Φ (ex x.1) (ex z.1) := fun x z => by
    rw [hK _ _ (hcy x) (hcy z)]
    refine Eq.trans ?_ (Finset.sum_coe_sort (topX X n) (fun s => ∑ t ∈ topX X n, K s t * ex x.1 s * ex z.1 t))
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Eq.trans ?_ (Finset.sum_coe_sort (topX X n) (fun t => K s.1 t * ex x.1 s.1 * ex z.1 t))
    exact Finset.sum_congr rfl fun t _ => by rw [ex_at, ex_at]
  have exz : ∀ (z : Finset V → ℤ), ∀ s ∈ topX X n, ex (X := X) (n := n) (fun s => z s.1) s = z s := fun z s hs => by unfold ex; rw [dif_pos hs]
  have hb : Function.Bijective A := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy, h1, h2⟩ := VX_perfect (β := β) hn H 0
      have c0 : CycX X n (fun _ => 0) := (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2)).map_zero
      have v : ∀ x' : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), A x' = 0 → ∀ s ∈ topX X n, ex x'.1 s = y s := fun x' hx' => h2 _ (hcy x') fun z hz => by
        have h3 := LinearMap.congr_fun hx' ⟨fun s => z s.1, by rw [kerEq X n _ hj]; exact hz⟩
        rw [hA] at h3
        rw [← VX_congr H (fun _ _ => rfl) (exz z)]
        exact h3
      refine Subtype.ext (funext fun s => ?_)
      have a := v x hx s.1 s.2
      have b := v 0 (map_zero A) s.1 s.2
      rw [ex_at] at a b
      exact a.trans b.symm
    · intro l
      obtain ⟨y, hy, h1, -⟩ := VX_perfect (β := β) hn H (l.comp (LinearEquiv.ofEq _ _ (kerEq X n _ hj).symm).toLinearMap)
      refine ⟨⟨fun s => y s.1, by rw [kerEq X n _ hj]; exact hy⟩, LinearMap.ext fun z => ?_⟩
      rw [hA, VX_congr H (exz y) (fun _ _ => rfl), h1 _ (hcy z)]
      show l _ = l z
      congr 1
      exact Subtype.ext (funext fun s => ex_at z.1 s)
  let q := Submodule.quotEquivOfEqBot _ (hbot H)
  refine ⟨(q.trans (LinearEquiv.ofBijective A hb)).trans q.dualMap, fun x z => ?_⟩
  show A (q (Submodule.Quotient.mk x)) (q (Submodule.Quotient.mk z)) = _
  have : ∀ z, q (Submodule.Quotient.mk z) = z := fun z => Submodule.quotEquivOfEqBot_apply_mk _ _ _
  rw [this, this, hA]
end Gen

end

section
open Classical LINKG LINKC

theorem Induced.eq {V : Type} [LinearOrder V] {X : Finset (Finset V)} {n : ℕ} {T : V → V} {h h' : F1.homology X ((n : ℤ) - 1) ≃ₗ[ℤ] F1.homology X ((n : ℤ) - 1)}
    (a : Induced X n T h) (b : Induced X n T h') (y : F1.homology X ((n : ℤ) - 1)) : h y = h' y := by
  induction y using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨z1, h1, h2⟩ := a z
    obtain ⟨z2, h3, h4⟩ := b z
    rw [h2, h4, Subtype.ext (h1.trans h3.symm)]

section Bij
variable {Z : Type} [AddCommGroup Z] [Module.Finite ℤ Z] [Module.Free ℤ Z]

theorem bij1 (E : Z ≃ₗ[ℤ] Module.Dual ℤ Z) (T1 T2 : Z →ₗ[ℤ] Z) (ε : ℤ) (hε : ε * ε = 1) (h : ∀ x z, E (T1 x) (T2 z) = ε * E x z) : Function.Bijective T1 := by
  let L : Z →ₗ[ℤ] Z := ε • (E.symm.toLinearMap ∘ₗ T2.dualMap ∘ₗ E.toLinearMap)
  have hL : ∀ x, L (T1 x) = x := fun x => by
    apply E.injective
    refine LinearMap.ext fun z => ?_
    show E (ε • E.symm (T2.dualMap (E (T1 x)))) z = E x z
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.dualMap_apply, h, smul_eq_mul, ← mul_assoc, hε, one_mul]
  have h1 : Function.Surjective L := fun x => ⟨T1 x, hL x⟩
  have h2 : Function.Injective L := OrzechProperty.injective_of_surjective_endomorphism L h1
  exact ⟨fun x y e => by rw [← hL x, ← hL y, e], fun y => ⟨L y, h2 (hL _)⟩⟩

theorem bij2 (E : Z ≃ₗ[ℤ] Module.Dual ℤ Z) (T1 T2 : Z →ₗ[ℤ] Z) (ε : ℤ) (hε : ε * ε = 1) (h : ∀ x z, E (T1 x) (T2 z) = ε * E x z) : Function.Bijective T2 :=
  bij1 ((Module.evalEquiv ℤ Z).trans E.dualMap) T2 T1 ε hε fun x z => h z x
end Bij

section Gen
variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]
  {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

theorem ind_ex (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (hρ : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C)) (g : U →ₗ[ℝ] U) (hg : Function.Injective g) (γ : C → C)
    (T : Bool → V → V) (hγ : ∀ b v, γ (mk b v) = mk b (T b v)) (hr : ∀ b, ∀ v ∈ X.biUnion id, ρ (mk b (T b v)) = g (ρ (mk b v))) (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ)
    (ε : ℤ) (hε : (SignType.sign (LinearMap.det g) : ℤ) = ε) (hε2 : ε * ε = 1)
    (E : F1.homology X ((n : ℤ) - 1) ≃ₗ[ℤ] Module.Dual ℤ (F1.homology X ((n : ℤ) - 1)))
    (hE : ∀ x z : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), E (Submodule.Quotient.mk x) (Submodule.Quotient.mk z) = VX n β mk ρ X Φ (ex x.1) (ex z.1)) :
    ∃ h1 h2, Induced X n (T false) h1 ∧ Induced X n (T true) h2 ∧ ∀ x z, E (h1 x) (h2 z) = ε * E x z := by
  have hj : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
  obtain ⟨T1, T2, h1, h2, -⟩ := trace_law hn H hρ g hg γ T hγ hr hΦ ε hε hε2 β
  let q := Submodule.quotEquivOfEqBot _ (hbot H)
  have hq : ∀ z, q (Submodule.Quotient.mk z) = z := fun z => Submodule.quotEquivOfEqBot_apply_mk _ _ _
  let r := q.trans (LinearEquiv.ofEq _ _ (kerEq X n _ hj))
  haveI : Module.Finite ℤ (F1.homology X ((n : ℤ) - 1)) := Module.Finite.equiv r.symm
  haveI : Module.Free ℤ (F1.homology X ((n : ℤ) - 1)) := Module.Free.of_equiv r.symm
  let c : (ZX X n →ₗ[ℤ] ZX X n) → F1.homology X ((n : ℤ) - 1) →ₗ[ℤ] F1.homology X ((n : ℤ) - 1) := fun L => r.symm.toLinearMap ∘ₗ L ∘ₗ r.toLinearMap
  have hc : ∀ (L : ZX X n →ₗ[ℤ] ZX X n) (R : V → V), (∀ z s, (L z).1 s = pushX X n R (ex z.1) s.1) → ∀ z : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)),
      ∃ z' : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), z'.1 = (fun s => pushX X n R (ex z.1) s.1) ∧ c L (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
    intro L R hL z
    refine ⟨(LinearEquiv.ofEq _ _ (kerEq X n _ hj)).symm (L (LinearEquiv.ofEq _ _ (kerEq X n _ hj) z)), funext fun s => hL _ s, ?_⟩
    show q.symm _ = _
    rw [LinearEquiv.symm_apply_eq, hq]
    show (LinearEquiv.ofEq _ _ (kerEq X n _ hj)).symm (L (LinearEquiv.ofEq _ _ (kerEq X n _ hj) (q (Submodule.Quotient.mk z)))) = _
    rw [hq]
  have hcy : ∀ x : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1)), CycX X n (ex x.1) := fun x => (ex_cyc x.1).2 (by rw [← kerEq X n _ hj]; exact x.2)
  have law : ∀ x z, E (c T1 x) (c T2 z) = ε * E x z := by
    intro x z
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨x', hx', e1⟩ := hc T1 _ h1 x
      obtain ⟨z', hz', e2⟩ := hc T2 _ h2 z
      rw [e1, e2, hE, hE, ← (VX_equi (β := β) hn H hρ g hg γ T hγ hr hΦ ε hε hε2 (hcy x) (hcy z)).2.2]
      refine VX_congr H (fun s hs => ?_) fun s hs => ?_
      · rw [hx']; unfold ex; rw [dif_pos hs]
      · rw [hz']; unfold ex; rw [dif_pos hs]
  exact ⟨LinearEquiv.ofBijective _ (bij1 E _ _ ε hε2 law), LinearEquiv.ofBijective _ (bij2 E _ _ ε hε2 law), hc T1 _ h1, hc T2 _ h2, law⟩
end Gen

end

section
open F1 F16 F74 Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder LINKB.xiOrd

section Cpf
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

theorem tc (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) :
    TwoCopies (Fintype.card B) XiVtx.mk (xiRay χ k) (cpf cs χ) (Xi cs χ ω k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := LINKC.xi_fan hM hω hk
  refine ⟨⟨h1, h2, h3, fun c hc c' hc' => (h4 c hc c' hc').trans (congrArg (F75.coneOf (xiRay χ k)) (by ext v; simp only [Finset.mem_inter])), h5⟩,
    fun b s => ?_, fun s hs => ?_, LINKB.mk_mono, fun v w h => absurd (XiVtx.mk.inj h).1 (by decide), fun a => ⟨a.half, a.vtx, rfl⟩⟩
  · rw [← LINKC.xi_half hM hω hk b s]
    constructor <;> intro h' <;> convert h'
  · have h := (REDRANKS.cpf_dimQ (F18.CoxFactor.mk B M W cs χ hM)).2
    have h1 : s.card ≤ (cpf cs χ).sup Finset.card := Finset.le_sup (f := Finset.card) hs
    unfold dim at h
    have h2 : (((cpf cs χ).sup Finset.card : ℕ) : ℤ) = Fintype.card B := by linarith
    omega

theorem mem_v {v : CPFVtx B} (hv : v ∈ (cpf cs χ).biUnion id) : v ∈ verts (cpf cs χ) := by
  refine Finset.mem_filter.2 ⟨hv, ?_⟩
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hv
  exact (F16.cpf_isComplex cs χ).2 s hs _ (Finset.singleton_subset_iff.2 h)

theorem img1 {γ' : XiVtx B → XiVtx B} {Φ : Finset (Finset (XiVtx B))} {c c' : Finset (XiVtx B)} (h : c' ∈ Φ) (he : ∀ a, a ∈ c' ↔ ∃ b ∈ c, γ' b = a) : c.image γ' ∈ Φ := by
  have : c.image γ' = c' := by ext a; rw [Finset.mem_image, he]
  rwa [this]

/-- the vertex maps of the element `w` -/
noncomputable def gW (cs : CoxeterSystem M W) (w : W) (a : XiVtx B) : XiVtx B := ⟨a.half, act cs w a.vtx⟩
/-- the vertex maps of the complex conjugation -/
noncomputable def gS (χ : Bicolouring cs) (a : XiVtx B) : XiVtx B := ⟨a.half, if a.half then SRx χ a.vtx else Sx χ a.vtx⟩

theorem ray_w (w : W) (b : Bool) (v : CPFVtx B) : xiRay χ k ⟨b, act cs w v⟩ = FUSSRAY.wL cs w (xiRay χ k ⟨b, v⟩) := by
  simp only [xiRay, xiAngle, act, FUSSRAY.wL, LinearMap.prodMap_apply, map_smul]

theorem xi_w (w : W) : ∀ c ∈ Xi cs χ ω k, c.image (gW cs w) ∈ Xi cs χ ω k :=
  fun c hc => img1 (ROTCM.Xi_act cs χ ω k w hc) fun a => by simp only [Finset.mem_image]; rfl

theorem xi_s (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) : ∀ c ∈ Xi cs χ ω k, c.image (gS χ) ∈ Xi cs χ ω k := by
  intro c hc
  have h := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
  unfold XiSymAt at h
  have h3 : c.image (xiT χ (1 : W)) ∈ Xi cs χ ω k := by
    rw [← h]
    refine (@Finset.mem_image _ _ (_) _ _ _).2 ⟨c, hc, ?_⟩
    ext a; simp only [Finset.mem_image]
  refine img1 h3 fun a => ?_
  have e : ∀ a, xiT χ (1 : W) a = gS χ a := fun ⟨b, v⟩ => by
    have := F74.Def.act_one cs v
    cases b <;> simp only [xiT, Tmap, this, gS] <;> rfl
  simp only [Finset.mem_image, e]

theorem sgn_cj : (SignType.sign (LinearMap.det (cjL B)) : ℤ) = (-1) ^ Fintype.card B := by
  rw [det_cjL]
  rcases Nat.even_or_odd (Fintype.card B) with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, sign_one]; rfl
  · rw [h.neg_one_pow, h.neg_one_pow]; simp [Left.sign_neg]

theorem cj_inj : Function.Injective (cjL B) := inj_of_det (by rw [det_cjL]; exact pow_ne_zero _ (by norm_num))

theorem inj_ray (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) :
    Set.InjOn (xiRay χ k) (AX XiVtx.mk (cpf cs χ) false ∪ AX XiVtx.mk (cpf cs χ) true : Finset (XiVtx B)) := ray_injC (tc hM hω hk)

set_option maxHeartbeats 400000 in
theorem linkcpf : LINKCPF := by
  intro B W _ _ M _ _ cs hM hn χ
  refine ⟨?_, fun ω hω k hk => ?_⟩
  · obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ cs hM χ
    exact ⟨ω, k, hω, hk⟩
  have Zt := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  refine ⟨fun v hv => ?_, fun β => ?_⟩
  · obtain ⟨-, -, a, b, c, d⟩ := Zt v hv
    exact ⟨⟨a, c.symm⟩, b, d.symm⟩
  have H := tc hM hω hk
  have hρ := inj_ray hM hω hk
  have hs2 : ((-1 : ℤ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  refine ⟨fun l => ⟨VX_perfect (β := β) hn H l, VX_perfect2 (β := β) hn H l⟩, fun x z hx hz => ⟨VX_count (β := β) hn H hx hz, ?_, fun w => ?_, ?_⟩⟩
  · have hz1 : ∀ c ∈ Xi cs χ ω k, c.image (FANZETA.Zv χ) ∈ Xi cs χ ω k := fun c hc => img1 (FANZETA.Xi_zeta cs hM χ hω k hk hc) fun a => by simp only [Finset.mem_image]
    have r0 : ∀ v ∈ (cpf cs χ).biUnion id, xiRay χ k ⟨true, v⟩ = ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k ⟨false, v⟩) := fun v _ => FANZETA.ray_true χ k v
    have r1 : ∀ v ∈ (cpf cs χ).biUnion id, xiRay χ k ⟨false, Rx χ v⟩ = ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k ⟨true, v⟩) := fun v hv => FANZETA.ray_R0 cs χ k hk (mem_v hv)
    have rv : ∀ v ∈ (cpf cs χ).biUnion id, Rx χ v ∈ (cpf cs χ).biUnion id := fun v hv => (Finset.mem_filter.1 (F47.OptApi.rx_mem_verts cs χ (mem_v hv))).1
    have hg1 : Function.Injective (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))) := inj_of_det (det_rot_pos _).ne'
    have hg2 : Function.Injective (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) ∘ₗ ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))) := by rw [LinearMap.coe_comp]; exact hg1.comp hg1
    have hd2 : (SignType.sign (LinearMap.det (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) ∘ₗ ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)))) : ℤ) = 1 := by
      rw [LinearMap.det_comp, sign_pos (mul_pos (det_rot_pos _) (det_rot_pos _))]; rfl
    have hz2 : ∀ c ∈ Xi cs χ ω k, c.image (FANZETA.Zv χ ∘ FANZETA.Zv χ) ∈ Xi cs χ ω k := fun c hc => by rw [← Finset.image_image]; exact hz1 _ (hz1 c hc)
    refine ⟨?_, VX_rot (β := β) hn H hρ (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))) (det_rot_pos _) (inj_of_det (det_rot_pos _).ne') (FANZETA.Zv χ) (Rx χ) (fun _ => rfl) (fun _ => rfl) rv r0 r1 hz1 hx hz⟩
    have h := VX_equi (β := β) hn H hρ (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) ∘ₗ ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)))
      hg2 (FANZETA.Zv χ ∘ FANZETA.Zv χ) (fun _ => Rx χ) (fun b v => by cases b <;> rfl)
      (fun b v hv => by
        cases b
        · rw [LinearMap.comp_apply, ← r0 v hv, r1 v hv]
        · rw [LinearMap.comp_apply, ← r1 v hv, r0 _ (rv v hv)])
      hz2 1 hd2 (by norm_num) hz hz
    exact h.1
  · have h := VX_equi (β := β) hn H hρ (FUSSRAY.wL cs w) (inj_of_det (det_wL_pos w).ne') (gW cs w) (fun _ => act cs w) (fun _ _ => rfl) (fun b v _ => ray_w w b v) (xi_w w) 1
      (by rw [sign_pos (det_wL_pos w)]; rfl) (by norm_num) hx hz
    exact ⟨h.1, h.2.2.trans (one_mul _)⟩
  · exact VX_equi (β := β) hn H hρ (cjL B) cj_inj (gS χ) (fun b => if b then SRx χ else Sx χ) (fun b v => by cases b <;> rfl)
      (fun b v hv => by
        obtain ⟨-, -, -, -, c, d⟩ := Zt v (mem_v hv)
        cases b
        · exact c.symm
        · exact d.symm) (xi_s hM hω hk) _ sgn_cj hs2 hx hz

set_option maxHeartbeats 2000000 in
theorem topiso : TOPISO := by
  intro B W _ _ M _ _ cs hM hn χ
  obtain ⟨ω₀, hω₀⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k₀, hk₀⟩ := F78.decorationExists_glue _ _ _ cs hM χ
  have hcm := REDRANKS.cpf_dimQ (F18.CoxFactor.mk B M W cs χ hM)
  refine ⟨?_, ?_⟩
  · have h := hcm.1.2 ∅ hcm.1.1.1 ((Fintype.card B : ℤ) - 2)
    have hl : link (cpf cs χ) ∅ = cpf cs χ := by
      ext s; unfold link; simp
    have h2 := h (by rw [show link _ ∅ = cpf cs χ from hl]; rw [show dim (cpf cs χ) = (Fintype.card B : ℤ) - 1 from hcm.2]; linarith)
    rwa [show link _ ∅ = cpf cs χ from hl] at h2
  let β₀ : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := LINKB.std B
  obtain ⟨ev, hev⟩ := ev_ex hn (tc hM hω₀ hk₀) β₀
  refine ⟨ev, hev, fun ω hω k hk β => ?_⟩
  have H := tc hM hω hk
  have hρ := inj_ray hM hω hk
  have Zt := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  have hs2 : ((-1 : ℤ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨E, hE⟩ := D_ex hn H β
  let co : (homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] homology (cpf cs χ) ((Fintype.card B : ℤ) - 1)) →
      (cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1) ≃ₗ[ℤ] cohomology (cpf cs χ) ((Fintype.card B : ℤ) - 1)) := fun h => (ev.trans h.symm.dualMap).trans ev.symm
  have hco : ∀ h a y, ev (co h a) (h y) = ev a y := fun h a y => by
    show ev (ev.symm (h.symm.dualMap (ev a))) (h y) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  have hD : ∀ y, ev ((E.trans ev.symm) y) = E y := fun y => ev.apply_symm_apply _
  refine ⟨E.trans ev.symm, fun x z => by rw [hD]; exact hE x z, fun w => ?_, ?_⟩
  · obtain ⟨h1, h2, a, b, law⟩ := ind_ex hn H hρ (FUSSRAY.wL cs w) (inj_of_det (det_wL_pos w).ne') (gW cs w) (fun _ => act cs w) (fun _ _ => rfl) (fun b v _ => ray_w w b v) (xi_w w) 1
      (by rw [sign_pos (det_wL_pos w)]; rfl) (by norm_num) E hE
    refine ⟨h1, co h1, a, hco h1, fun y => ev.injective (LinearMap.ext fun z => ?_)⟩
    obtain ⟨z, rfl⟩ := h1.surjective z
    rw [hco, hD, hD]
    have := law y z
    rwa [one_mul, ← a.eq b z] at this
  · obtain ⟨h1, h2, a, b, law⟩ := ind_ex hn H hρ (cjL B) cj_inj (gS χ) (fun b => if b then SRx χ else Sx χ) (fun b v => by cases b <;> rfl)
      (fun b v hv => by
        obtain ⟨-, -, -, -, c, d⟩ := Zt v (mem_v hv)
        cases b
        · exact c.symm
        · exact d.symm) (xi_s hM hω hk) _ sgn_cj hs2 E hE
    refine ⟨h1, h2, co h1, co h2, a, b, hco h1, hco h2, fun y => ev.injective (LinearMap.ext fun z => ?_)⟩
    obtain ⟨z, rfl⟩ := h2.surjective z
    rw [map_smul, LinearMap.smul_apply, hco, hD, hD, law, smul_eq_mul]
end Cpf

end

section
open F1 F16 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1 Classical LINKG LINKC
attribute [local instance] FUSS.FussVtx.linearOrder LINKC.copOrd

set_option maxHeartbeats 1000000 in
theorem linkfuss : LINKFUSS := by
  intro B W _ _ M _ _ cs hM hn2 χ m hm2
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ Fintype.card B := by omega
  have hex := (LINKC.unitProof_LINKC B W M cs hM (by omega) χ m hm).1 hm2
  have hcd : ∀ s ∈ cpfL cs χ m, s.card ≤ Fintype.card B := by
    obtain ⟨Φ, hF, -⟩ := hex
    exact (twoCopies hM hm hF).card
  refine ⟨hex, hcd, fun Φ hF hC hZ β => ?_⟩
  have H := twoCopies hM hm hF
  have hX := isComplex H
  have hρ := LINKC.ray_inj hM hm hX
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have hs2 : ((-1 : ℤ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  have hu : ∀ (u : W), ∀ c ∈ Φ, c.image (lft fun _ => fuAct cs u) ∈ Φ := fun u => img_lft (hF.2.2.1 u) fun _ => rfl
  have hc : ∀ c ∈ Φ, c.image (lft (S12 χ m)) ∈ Φ := img_lft hC fun _ => rfl
  have r0 := fun v (hv : v ∈ (cpfL cs χ m).biUnion id) => (rays hM hm (mem_vx hX hv)).1
  have r1 := fun v (hv : v ∈ (cpfL cs χ m).biUnion id) => (rays hM hm (mem_vx hX hv)).2.1
  have hit : ∀ (j : ℕ) {w : FussVtx B}, w ∈ verts (cpfL cs χ m) → (fuR χ m)^[j] w ∈ verts (cpfL cs χ m) := by
    intro j
    induction j with
    | zero => intro w hw; exact hw
    | succ j ih => intro w hw; rw [Function.iterate_succ_apply']; exact (U.1 _ (ih hw)).2.1
  have rv : ∀ v ∈ (cpfL cs χ m).biUnion id, RL χ m v ∈ (cpfL cs χ m).biUnion id := fun v hv => (Finset.mem_filter.1 (hit _ (mem_vx hX hv))).1
  refine ⟨fun l => ⟨VX_perfect (β := β) hn H l, VX_perfect2 (β := β) hn H l⟩, fun x z hx hz => ⟨VX_count (β := β) hn H hx hz, ?_, fun w => ?_, ?_⟩⟩
  · have hg1 : Function.Injective (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) := inj_of_det (det_rot_pos _).ne'
    have hg2 : Function.Injective (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) ∘ₗ rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) := by rw [LinearMap.coe_comp]; exact hg1.comp hg1
    have hd2 : (SignType.sign (LinearMap.det (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) ∘ₗ rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)))) : ℤ) = 1 := by
      rw [LinearMap.det_comp, sign_pos (mul_pos (det_rot_pos _) (det_rot_pos _))]; rfl
    have hz2 : ∀ c ∈ Φ, c.image (zt χ m ∘ zt χ m) ∈ Φ := fun c hc => by rw [← Finset.image_image]; exact hZ _ (hZ c hc)
    refine ⟨?_, VX_rot (β := β) hn H hρ _ (det_rot_pos _) hg1 (zt χ m) (RL χ m) (fun _ => rfl) (fun _ => rfl) rv r0 r1 hZ hx hz⟩
    have h := VX_equi (β := β) hn H hρ _ hg2 (zt χ m ∘ zt χ m) (fun _ => RL χ m) (fun b v => by cases b <;> rfl)
      (fun b v hv => by
        cases b
        · rw [LinearMap.comp_apply]; exact (r1 v hv).trans (congrArg _ (r0 v hv))
        · rw [LinearMap.comp_apply]; exact (r0 _ (rv v hv)).trans (congrArg _ (r1 v hv))) hz2 1 hd2 (by norm_num) hz hz
    exact h.1
  · have h := VX_equi (β := β) hn H hρ (wL cs w) (inj_of_det (det_wL_pos w).ne') (lft fun _ => fuAct cs w) (fun _ => fuAct cs w) (fun _ _ => rfl)
      (fun b v hv => ((U.1 v (mem_vx hX hv)).1 w).2 b) (hu w) 1 (by rw [sign_pos (det_wL_pos w)]; rfl) (by norm_num) hx hz
    exact ⟨h.1, h.2.2.trans (one_mul _)⟩
  · exact VX_equi (β := β) hn H hρ (LINKC.cjL B) cj_inj (lft (S12 χ m)) (S12 χ m) (fun _ _ => rfl)
      (fun b v hv => (rays hM hm (mem_vx hX hv)).2.2.1 b) hc _ sgn_cj hs2 hx hz

end

section
open F1 F16 F74 Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder LINKB.xiOrd

theorem vs1 {V : Type} [LinearOrder V] (T : V → V) (a : V) : vs T {a} = 1 := by
  unfold vs
  rw [Finset.singleton_product_singleton, Finset.filter_singleton, if_neg (by simp)]; simp

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

theorem mem_b {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : v ∈ (cpf cs χ).biUnion id := (Finset.mem_filter.1 hv).1

theorem top1 (h1 : Fintype.card B = 1) (s : Finset (CPFVtx B)) : s ∈ topX (cpf cs χ) (Fintype.card B) ↔ ∃ v ∈ verts (cpf cs χ), s = {v} := by
  rw [mem_topX, h1]
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 b
    exact ⟨v, mem_v (Finset.mem_biUnion.2 ⟨_, a, Finset.mem_singleton_self v⟩), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(Finset.mem_filter.1 hv).2, Finset.card_singleton v⟩

theorem psh1 (h1 : Fintype.card B = 1) {T : CPFVtx B → CPFVtx B} (hT : ∀ u ∈ verts (cpf cs χ), ∀ v ∈ verts (cpf cs χ), T u = T v → u = v) (c : Finset (CPFVtx B) → ℤ) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    psh cs χ T c {T v} = c {v} := by
  have h := push_image (X := cpf cs χ) (n := Fintype.card B) (T := T) (fun u hu v hv => hT u (mem_v hu) v (mem_v hv)) c ((top1 h1 _).2 ⟨v, hv, rfl⟩)
  rw [Finset.image_singleton, vs1, one_mul] at h
  exact h

theorem psh1' (h1 : Fintype.card B = 1) {T : CPFVtx B → CPFVtx B} (hT : ∀ u ∈ verts (cpf cs χ), ∀ v ∈ verts (cpf cs χ), T u = T v → u = v) (c : Finset (CPFVtx B) → ℤ) {e : CPFVtx B} (he : psh cs χ T c {e} = 1) :
    ∃ v ∈ verts (cpf cs χ), T v = e ∧ c {v} = 1 := by
  have h0 : psh cs χ T c {e} ≠ 0 := by rw [he]; exact one_ne_zero
  obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
  obtain ⟨v, hv, rfl⟩ := (top1 h1 _).1 a
  rw [Finset.image_singleton] at b
  have hb := Finset.singleton_injective b
  exact ⟨v, hv, hb, by rw [← psh1 h1 hT c hv, hb, he]⟩

set_option maxHeartbeats 1000000 in
theorem otherway : OTHERWAY := by
  refine ⟨ex1, ?_⟩
  intro B W _ _ M _ _ cs hM h1 χ ω hω k hk β
  have hn : 1 ≤ Fintype.card B := by omega
  have H := tc hM hω hk
  have hρ := inj_ray hM hω hk
  have hX := isComplex H
  have Zt := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  have L := (linkcpf B W M cs hM hn χ).2 ω hω k hk
  have L3 := (L.2 β).2
  have hs2 : ((-1 : ℤ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  have inj : ∀ u ∈ verts (cpf cs χ), ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, u⟩ = xiRay χ k ⟨false, v⟩ → u = v := fun u hu v hv h =>
    (XiVtx.mk.inj (hρ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_b hu))) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_b hv))) h)).2
  have mS : ∀ v ∈ verts (cpf cs χ), Sx χ v ∈ verts (cpf cs χ) := fun v hv => (Zt v hv).2.2.1
  have mR : ∀ v ∈ verts (cpf cs χ), Rx χ v ∈ verts (cpf cs χ) := fun v hv => (Zt v hv).2.1.1
  have rS : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, Sx χ v⟩ = FANZETA.conj (xiRay χ k ⟨false, v⟩) := fun v hv => (Zt v hv).2.2.2.2.1.symm
  have rR : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, Rx χ v⟩ = ROTCM.rotL B (2 * Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k ⟨false, v⟩) := fun v hv => ROTCM.ray_R cs χ k hk false hv
  have SS : ∀ v ∈ verts (cpf cs χ), Sx χ (Sx χ v) = v := fun v hv => inj _ (mS _ (mS _ hv)) _ hv (by rw [rS _ (mS _ hv), rS _ hv]; unfold FANZETA.conj; simp)
  have iS : ∀ u ∈ verts (cpf cs χ), ∀ v ∈ verts (cpf cs χ), Sx χ u = Sx χ v → u = v := fun u hu v hv h => by rw [← SS u hu, h, SS v hv]
  have iR : ∀ u ∈ verts (cpf cs χ), ∀ v ∈ verts (cpf cs χ), Rx χ u = Rx χ v → u = v := fun u hu v hv h => inj u hu v hv (by
    have h2 : xiRay χ k ⟨false, Rx χ u⟩ = xiRay χ k ⟨false, Rx χ v⟩ := by rw [h]
    rw [rR _ hu, rR _ hv] at h2
    have hp : 0 < LinearMap.det (ROTCM.rotL B (2 * Real.pi / ((χ.order : ℝ) + 2))) := det_rot_pos _
    exact inj_of_det hp.ne' h2)
  -- the angle
  have hsin : Real.sin (2 * Real.pi / ((χ.order : ℝ) + 2)) ≠ 0 := by
    have ho : (1 : ℝ) ≤ (χ.order : ℝ) := by exact_mod_cast (orderOf_pos _ : 0 < orderOf _)
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have ne0 : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, v⟩ ≠ 0 := fun v hv h => by
    have h2 : xiRay χ k ⟨true, v⟩ = xiRay χ k ⟨false, v⟩ := by rw [← (Zt v hv).2.1.2.1, h, FANZETA.zmul_eq, map_zero]
    have := (XiVtx.mk.inj (hρ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_b hv))) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_b hv))) h2)).1
    exact absurd this (by decide)
  -- two different vertices
  obtain ⟨a, ha⟩ : ∃ a, a ∈ verts (cpf cs χ) := by
    have h := (REDRANKS.cpf_dimQ (F18.CoxFactor.mk B M W cs χ hM)).2
    unfold dim at h
    have h2 : (((cpf cs χ).sup Finset.card : ℕ) : ℤ) = Fintype.card B := by linarith
    obtain ⟨s, hs, h3⟩ := Finset.exists_mem_eq_sup (cpf cs χ) ⟨∅, hX.1⟩ Finset.card
    obtain ⟨v, hv, -⟩ := (top1 h1 s).1 (mem_topX.2 ⟨hs, by omega⟩)
    exact ⟨v, hv⟩
  have hab : Rx χ a ≠ a := fun h => by
    have h2 := rR a ha
    rw [h, ROTCM.rotL_apply] at h2
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    simp only at e1 e2
    set u := (xiRay χ k ⟨false, a⟩).1 with hu
    set v := (xiRay χ k ⟨false, a⟩).2 with hv
    set c := Real.cos (2 * Real.pi / ((χ.order : ℝ) + 2))
    set s := Real.sin (2 * Real.pi / ((χ.order : ℝ) + 2))
    have q : ((c - 1) ^ 2 + s ^ 2) ≠ 0 := by positivity
    have f1 : ((c - 1) ^ 2 + s ^ 2) • u = 0 := by
      have : ((c - 1) ^ 2 + s ^ 2) • u = (c - 1) • ((c • u - s • v) - u) + s • ((s • u + c • v) - v) := by module
      rw [this, sub_eq_zero.2 e1.symm, sub_eq_zero.2 e2.symm, smul_zero, smul_zero, add_zero]
    have f2 : ((c - 1) ^ 2 + s ^ 2) • v = 0 := by
      have : ((c - 1) ^ 2 + s ^ 2) • v = (c - 1) • ((s • u + c • v) - v) - s • ((c • u - s • v) - u) := by module
      rw [this, sub_eq_zero.2 e1.symm, sub_eq_zero.2 e2.symm, smul_zero, smul_zero, sub_zero]
    exact ne0 a ha (Prod.ext ((smul_eq_zero.1 f1).resolve_left q) ((smul_eq_zero.1 f2).resolve_left q))
  let b := Rx χ a
  have hb : b ∈ verts (cpf cs χ) := mR a ha
  let z : Finset (CPFVtx B) → ℤ := fun s => (if s = {a} then 1 else 0) - (if s = {b} then 1 else 0)
  have za : z {a} = 1 := by
    have : ({a} : Finset (CPFVtx B)) ≠ {b} := fun h => hab (Finset.singleton_injective h).symm
    simp only [z, if_true, if_neg this, sub_zero]
  have z1 : ∀ c, z {c} = 1 → c = a := fun c hc => by
    by_contra h
    have : ({c} : Finset (CPFVtx B)) ≠ {a} := fun h' => h (Finset.singleton_injective h')
    simp only [z, if_neg this] at hc
    split_ifs at hc <;> norm_num at hc
  have hz : CycX (cpf cs χ) (Fintype.card B) z := by
    refine (bd_iff hX _ _ (by ring) z).2 fun g => ?_
    have e : ∀ s ∈ topX (cpf cs χ) (Fintype.card B), z s * ∑ v ∈ s, F1.sign s v * g (s.erase v) = z s * g ∅ := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := (top1 h1 s).1 hs
      rw [Finset.sum_singleton]
      have h5 : F1.sign {v} v = 1 := by
        unfold F1.sign
        rw [Finset.filter_singleton, if_neg (lt_irrefl _)]; simp
      rw [h5, one_mul]; congr 2; simp
    refine (Finset.sum_congr rfl e).trans ?_
    rw [← Finset.sum_mul]
    have : ∑ s ∈ topX (cpf cs χ) (Fintype.card B), z s = 0 := by
      simp only [z]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos ((top1 h1 _).2 ⟨a, ha, rfl⟩), if_pos ((top1 h1 _).2 ⟨b, hb, rfl⟩), sub_self]
    rw [this, zero_mul]
  by_contra hcon
  have hall : ∀ x, CycX (cpf cs χ) (Fintype.card B) x → Lam cs χ ω k β (psh cs χ (SRx χ) x) (psh cs χ (Sx χ) z) = (-1) ^ Fintype.card B * Lam cs χ ω k β x z := fun x hx => by
    by_contra h; exact hcon ⟨x, z, hx, hz, h⟩
  have cS : ∀ x, CycX (cpf cs χ) (Fintype.card B) x → CycX (cpf cs χ) (Fintype.card B) (psh cs χ (Sx χ) x) := fun x hx => (L3 x x hx hx).2.2.2.1
  have cT : ∀ x, CycX (cpf cs χ) (Fintype.card B) x → CycX (cpf cs χ) (Fintype.card B) (psh cs χ (SRx χ) x) := fun x hx => (L3 x x hx hx).2.2.2.2.1
  have cR : ∀ x, CycX (cpf cs χ) (Fintype.card B) x → CycX (cpf cs χ) (Fintype.card B) (psh cs χ (Rx χ) x) := fun x hx => (L3 x x hx hx).2.1.1
  let z2 := psh cs χ (Rx χ) (psh cs χ (Sx χ) z)
  let y := psh cs χ (Sx χ) z2
  have hz2 : CycX (cpf cs χ) (Fintype.card B) z2 := cR _ (cS _ hz)
  have hy : CycX (cpf cs χ) (Fintype.card B) y := cS _ hz2
  have hyz : ∀ s ∈ topX (cpf cs χ) (Fintype.card B), psh cs χ (Sx χ) y s = z2 s := by
    intro s hs
    obtain ⟨v, hv, rfl⟩ := (top1 h1 s).1 hs
    have h2 : psh cs χ (Sx χ) y {Sx χ (Sx χ v)} = z2 {v} := by rw [psh1 h1 iS y (mS v hv)]; exact psh1 h1 iS z2 hv
    rwa [SS v hv] at h2
  have key : ∀ x, CycX (cpf cs χ) (Fintype.card B) x → Lam cs χ ω k β y x = Lam cs χ ω k β (psh cs χ (Rx χ) z) x := fun x hx => by
    have a1 := (L3 _ _ (cT x hx) (cS z hz)).2.1.2
    have a2 := (L3 y x hy hx).2.2.2.2.2
    have a3 := (L3 x z hx hz).2.1.2
    have a4 : Lam cs χ ω k β (psh cs χ (Sx χ) y) (psh cs χ (SRx χ) x) = Lam cs χ ω k β z2 (psh cs χ (SRx χ) x) := VX_congr H hyz fun _ _ => rfl
    rw [hall x hx, a3, ← a4, a2, ← mul_assoc, ← mul_assoc, hs2, one_mul, one_mul] at a1
    exact a1.symm
  obtain ⟨K, hK⟩ := VX_bil hn H β
  obtain ⟨x0, hx0, -, hu⟩ := VX_perfect (β := β) hn H 0
  have hw : CycX (cpf cs χ) (Fintype.card B) (psh cs χ (Rx χ) z) := cR z hz
  have hd : CycX (cpf cs χ) (Fintype.card B) (fun s => y s - psh cs χ (Rx χ) z s) := by
    have h := (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)).map_sub (fun s => y s.1) (fun s => psh cs χ (Rx χ) z s.1)
    exact h.trans (by rw [show F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => y s.1) = 0 from hy, show F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => psh cs χ (Rx χ) z s.1) = 0 from hw, sub_zero])
  have c0 : CycX (cpf cs χ) (Fintype.card B) (fun _ => 0) := (F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)).map_zero
  have u1 := hu _ hd fun x hx => by
    have k1 := key x hx
    unfold Lam at k1
    rw [hK _ _ hy hx, hK _ _ hw hx, ← sub_eq_zero, ← Finset.sum_sub_distrib] at k1
    rw [hK _ _ hd hx]
    refine Eq.trans ?_ k1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have u0 := hu _ c0 fun x hx => by rw [hK _ _ c0 hx]; simp
  have fin : ∀ s ∈ topX (cpf cs χ) (Fintype.card B), y s = psh cs χ (Rx χ) z s := fun s hs => by
    have h := (u1 s hs).trans (u0 s hs).symm
    exact sub_eq_zero.1 h
  have he : Sx χ (Rx χ (Sx χ a)) ∈ verts (cpf cs χ) := mS _ (mR _ (mS _ ha))
  have hval : y {Sx χ (Rx χ (Sx χ a))} = 1 := by
    show psh cs χ (Sx χ) z2 {Sx χ (Rx χ (Sx χ a))} = 1
    rw [psh1 h1 iS z2 (mR _ (mS _ ha))]
    show psh cs χ (Rx χ) (psh cs χ (Sx χ) z) {Rx χ (Sx χ a)} = 1
    rw [psh1 h1 iR _ (mS _ ha), psh1 h1 iS _ ha, za]
  rw [fin _ ((top1 h1 _).2 ⟨_, he, rfl⟩)] at hval
  obtain ⟨c, hc, h3, h4⟩ := psh1' h1 iR z hval
  rw [z1 c h4] at h3
  have h5 := rR a ha
  rw [h3, rS _ (mR _ (mS _ ha)), rR _ (mS _ ha), rS _ ha, ROTCM.rotL_apply, ROTCM.rotL_apply] at h5
  unfold FANZETA.conj at h5
  have e1 := congrArg Prod.fst h5
  have e2 := congrArg Prod.snd h5
  simp only at e1 e2
  set u := (xiRay χ k ⟨false, a⟩).1 with hu'
  set v := (xiRay χ k ⟨false, a⟩).2 with hv'
  set c' := Real.cos (2 * Real.pi / ((χ.order : ℝ) + 2))
  set s := Real.sin (2 * Real.pi / ((χ.order : ℝ) + 2))
  have q : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hsin
  have f1 : (2 * s) • v = 0 := by
    have : (2 * s) • v = (c' • u - s • (-v)) - (c' • u - s • v) := by module
    rw [this, sub_eq_zero.2 e1]
  have f2 : (2 * s) • u = 0 := by
    have : (2 * s) • u = (s • u + c' • v) - (-(s • u + c' • (-v))) := by module
    rw [this, sub_eq_zero.2 e2.symm]
  exact ne0 a ha (Prod.ext ((smul_eq_zero.1 f2).resolve_left q) ((smul_eq_zero.1 f1).resolve_left q))
end

end

theorem unitProof_FCJOINB : UNIT_FCJOINB := ⟨linkwedge, linkcpf, topiso, linkfuss, otherway⟩

end FCJOINB
