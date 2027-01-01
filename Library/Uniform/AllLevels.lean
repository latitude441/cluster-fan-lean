/-
The theorem on convex polytopes of the paper on doubled cluster fans, at every level and for rank at least 3, with one
criterion: the fan of level m comes from a convex polytope exactly when m (n - 2) (h - 4) <= 2, where n is the rank and
h the Coxeter number.
Proof in words: at level one the realizations exist exactly for at most 10 reflections (file Polytope), and the diagram
criterion (file Small) says that this is the inequality at m = 1. At levels at least 2 there is exactly one fan of level
m (library file Fanone), it is polytopal exactly when h <= 4 and not polytopal exactly when h > 4 (file Higher), and the
diagram criterion says that 2 < m (n - 2) (h - 4) exactly when h > 4.
No case split on types and no classification.
Fidelity: irreducible finite Coxeter system, either bicolouring, rank at least 3 (ranks 1 and 2 are not restated here).
At level one the family is the one of the decoration; at levels at least 2 it is the fan of level m.
-/
module

public import Library.Uniform.Polytope
public import Library.Steps.Fanone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace UniformFan

section LevelOne
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight O1 Below)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem level_one_criterion (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) :
    ((∃ P, IsFaceFanOf cs χ ω k P) ↔ 1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    ((∃ P, IsNormalFanOf cs χ ω k P) ↔ 1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔
      1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) := by
  have h := polytope_level_one B W M cs hM hc χ ω hω k hk N hN
  have d := (criterion hM χ (m := 1) le_rfl).2
  have key : Nat.card {t : W // cs.IsReflection t} ≤ 10 ↔ 1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2 := by
    omega
  exact ⟨h.1.trans key, h.2.1.trans key, h.2.2.trans key⟩

end LevelOne

section Higher
open F1 F16 F74 FUSS FUSSRED
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

theorem higher_level_criterion (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    (∃! Φ, UniformBC.FANONE.IsFan cs χ m Φ) ∧
    ∀ Φ, UniformBC.FANONE.IsFan cs χ m Φ →
      (UniformBC.Geometry.Polytopal (UniformBC.FUSSNP.rays χ m) Φ ↔
        m * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
      (UniformBC.FUSSNP.NotPolytopal (UniformBC.FUSSNP.rays χ m) Φ ↔
        2 < m * (Fintype.card B - 2) * (χ.order - 4)) := by
  refine ⟨(FANONE.exactlyone B W M cs hM χ m (by omega)).1, fun Φ hΦ => ?_⟩
  have h := UniformBC.Geometry.higher_criterion cs hM χ hc hm hΦ
  have d := (criterion hM χ (m := m) (by omega)).2
  have key : 4 < χ.order ↔ 2 < m * (Fintype.card B - 2) * (χ.order - 4) := by
    constructor
    · intro h4; exact d.2 ⟨hc, Or.inr ⟨hm, h4⟩⟩
    · intro h2
      rcases (d.1 h2).2 with ⟨h1, -⟩ | ⟨-, h4⟩
      · omega
      · exact h4
  have key' : χ.order ≤ 4 ↔ m * (Fintype.card B - 2) * (χ.order - 4) ≤ 2 := by
    rw [← Nat.not_lt, ← Nat.not_lt]
    exact not_congr key
  exact ⟨h.1.trans key', h.2.trans key⟩

end Higher

end UniformFan
#print axioms UniformFan.level_one_criterion
#print axioms UniformFan.higher_level_criterion
