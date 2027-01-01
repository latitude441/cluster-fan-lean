/-
The theorem on convex polytopes of the paper on doubled cluster fans, at level one and for rank at least 3, composed
from the files Small, Higher and Sufficiency of this folder.
Proof in words: at level one the face fan exists exactly when the spectral radius of N is less than 2 (Sufficiency);
it is less than 2 for at most 10 reflections (Small: a positive vector f with N f < 2 f) and more than 2 otherwise
(Higher). At levels at least 2 the fan is polytopal exactly when the Coxeter number is at most 4 (Higher).
No case split on types and no classification.
Fidelity: irreducible finite Coxeter system, either bicolouring, rank at least 3 (ranks 1 and 2 are not restated here).
-/
module

public import Library.Uniform.Small
public import Library.Uniform.Higher
public import Library.Uniform.Sufficiency
public import Library.Steps.Fanone
public import Library.Base010.LocalDim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace UniformFan
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight O1 Below)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem polytope_level_one (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) :
    ((∃ P, IsFaceFanOf cs χ ω k P) ↔ Nat.card {t : W // cs.IsReflection t} ≤ 10) ∧
    ((∃ P, IsNormalFanOf cs χ ω k P) ↔ Nat.card {t : W // cs.IsReflection t} ≤ 10) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔
      Nat.card {t : W // cs.IsReflection t} ≤ 10) := by
  have h := (UniformSuff.criterion B W M cs hM hc χ ω hω k hk N hN).2
  have key : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 ↔
      Nat.card {t : W // cs.IsReflection t} ≤ 10 := by
    constructor
    · intro hr
      by_contra h10
      have := UniformBC.FANRAD.first_radius (cs := cs) (χ := χ) (ω := ω) (N := N) hω hM hc (by omega) hN
      exact absurd (hr.trans this) (lt_irrefl _)
    · intro h10
      obtain ⟨N', f, -, -, hr, hall⟩ := common_vector cs hM hc h10
      have e : N = N' := ((hall χ ω hω).1 N).1 hN
      rw [e]; exact hr
  exact ⟨h.2.2.1.trans key, h.2.1.trans key, h.2.2.2.trans key⟩

/-- The family whose polytopality the theorems of this folder decide is a complete simplicial fan.
Proof in words: the library's completeness theorem for the doubled cluster fan of a decoration (Fanone, `xi_fan`). -/
theorem decorated_fan (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) :
    F74.IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (F74.xiRay χ k) (F74.Xi cs χ ω k) :=
  (FANONE.xi_fan cs χ hM hω hk).1

/-- Rank at least 3 and more than 10 reflections: there is a decorated system whose family is a complete
simplicial fan and is neither a face fan nor a normal fan.
Proof in words: the witness of the exclusion theorem (Higher), which is a complete fan by `decorated_fan`. -/
theorem exclusion_with_fan (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (h10 : 10 < Nat.card {t : W // cs.IsReflection t}) :
    ∃ (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      IsFundamentalWeights M ω ∧ IsDecoration cs χ k ∧
      F74.IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (F74.xiRay χ k) (F74.Xi cs χ ω k) ∧
      (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P := by
  obtain ⟨χ, ω, k, hω, hk, h1, h2⟩ := UniformBC.FANRAD.uniform_exclusion B W M cs hM hc h10
  exact ⟨χ, ω, k, hω, hk, decorated_fan B W M cs hM χ ω hω k hk, h1, h2⟩

/-- The data about which the theorems of this file speak exist for every finite irreducible Coxeter system.
Proof in words: the library's existence theorem for a bicolouring, fundamental weights, a decoration and the fan
matrix. -/
theorem data_witness (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) :
    ∃ (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (N : Matrix B B ℝ),
      IsFundamentalWeights M ω ∧ IsDecoration cs χ k ∧ IsFanMatrix cs χ ω N :=
  FANRHO.data_exist B W M cs hM

/-- At most 10 reflections: the fan is the fan of the faces of a convex polytope with the origin inside (the convex
hull of a finite set that contains a positive multiple of each vector), and it is the normal fan of a convex polytope
(the convex hull of a finite set of linear functions).
Proof in words: the fan matrix has a positive vector as strictly convex height (Small); the height gives a convex
function whose sublevel set is the first polytope (Sufficiency). For the second, the normal-fan statement gives one
linear function for each maximal cone; the convex hull of these finitely many functions has the same maxima, because
the fan is complete. -/
theorem polytope_exists (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (h10 : Nat.card {t : W // cs.IsReflection t} ≤ 10) :
    (∃ P : Set ((B →₀ ℝ) × (B →₀ ℝ)),
        ((∃ S : Set ((B →₀ ℝ) × (B →₀ ℝ)), S.Finite ∧ P = convexHull ℝ S) ∧ ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ P) ∧
        IsFaceFanOf cs χ ω k P) ∧
      ∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ S) := by
  classical
  obtain ⟨N, f, -, -, -, hall⟩ := common_vector cs hM hc h10
  have hN : IsFanMatrix cs χ ω N := ((hall χ ω hω).1 N).2 rfl
  have hH : IsHeight cs ω N f := (hall χ ω hω).2
  obtain ⟨g, -, -, -, hQ, -, hfin, hhull, habs, hface⟩ :=
    (UniformSuff.sufficiency B W M cs hM hc χ ω hω k hk N hN f hH).2.2.2
  refine ⟨⟨{z | g z ≤ 1}, ⟨⟨_, hfin, hhull⟩, habs⟩, hface⟩, ?_⟩
  have hconv : Convex ℝ {L | FANROWCERT.Below cs χ ω f L} := by
    intro L1 h1 L2 h2 a b ha hb hab n w i
    have e1 := mul_le_mul_of_nonneg_left (h1 n w i) ha
    have e2 := mul_le_mul_of_nonneg_left (h2 n w i) hb
    have e3 : a * f i + b * f i = f i := by rw [← add_mul, hab, one_mul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hcomp := decorated_fan B W M cs hM χ ω hω k hk
  choose p hp hcone using hQ
  let S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) :=
    Set.range fun c : {c // c ∈ facets (F74.Xi cs χ ω k)} => p c.1 c.2
  have hS : convexHull ℝ S ⊆ {L | FANROWCERT.Below cs χ ω f L} :=
    convexHull_min (by rintro _ ⟨c, rfl⟩; exact hp c.1 c.2) hconv
  refine ⟨S, Set.finite_range _, fun c hc' => ⟨p c hc', subset_convexHull ℝ S ⟨⟨c, hc'⟩, rfl⟩, ?_⟩⟩
  ext z
  constructor
  · intro hz q hq
    rw [hcone c hc'] at hz
    exact hz q (hS hq)
  · intro hz
    obtain ⟨c0, hc0, hz0⟩ := hcomp.2.2.2.2 z Submodule.mem_top
    obtain ⟨c1, hc1, hsub⟩ := F10.LocalDim.exists_facet hc0
    have hz1 : z ∈ F74.coneOf (F74.xiRay χ k) c1 := by
      obtain ⟨l, hl, rfl⟩ := hz0
      refine ⟨fun a => if a ∈ c0 then l a else 0, fun a _ => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact hl a h
        · exact le_rfl
      · simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
    have hz2 : z ∈ {z | ∀ q ∈ {L | FANROWCERT.Below cs χ ω f L}, q z ≤ p c1 hc1 z} := by
      rw [← hcone c1 hc1]; exact hz1
    have h1 : p c1 hc1 z ≤ p c hc' z := hz _ (subset_convexHull ℝ S ⟨⟨c1, hc1⟩, rfl⟩)
    rw [hcone c hc']
    exact fun q hq => (hz2 q hq).trans h1

end UniformFan
#print axioms UniformFan.polytope_level_one
#print axioms UniformFan.decorated_fan
#print axioms UniformFan.exclusion_with_fan
#print axioms UniformFan.data_witness
#print axioms UniformFan.polytope_exists
