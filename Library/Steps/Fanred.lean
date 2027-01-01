/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fangapa

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-!
# One theorem for reducible groups: return maps with a symmetry of the diagram

SOURCE: the paper, the one theorem that contains Theorem 7.3 and Theorem 7.7. Let `W = W_1 × ... × W_m` with irreducible `W_k`, each with a colouring. Let `T` be an automorphism of `CPF(W)` and `π` a
permutation such that `T` maps `CPF(W_k)` onto `CPF(W_π(k))` for each `k`. For each cycle of `π`, of length `r`, suppose that for one `k` in it the map `T^r` on `CPF(W_k)` is induced, on one of the two copies, by
`z ↦ ζ_k^j g z` or by `z ↦ ζ_k^j g conj(z)`, where `g` is an isometry of `V_k` that normalises `W_k` and `j ≡ e(g)` modulo 2. Then the orbit complex of `T` on `CPF(W)` is pure and Cohen-Macaulay over `ℤ`.

The hand proof and the statement of fidelity are in the doc comment of the main theorem at the end of this file.
-/

namespace FANRED

open F1 F16 F18 L85Cyc

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

/-- `S` is the map of the vertices of `CPF(W)`, `W` irreducible, that `z ↦ ζ^j g z` (`c = false`) or `z ↦ ζ^j g conj(z)` (`c = true`) induces on the copy `ν`: `ρ_ν(S v)` is the image of `ρ_ν(v)`. Here `ζ = exp(πi/(h+2))`, `g` is an
isometry of `V` that normalises `W`, `e = e(g)`, and `j ≡ e` modulo 2. -/
def IsRet (Q : CoxFactor) (S : CPFVtx Q.B → CPFVtx Q.B) : Prop :=
  ∃ k, F74.IsDecoration Q.cs Q.chi k ∧ ∃ (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)) (e c ν : Bool) (j : ℤ), FANGAPA.IsNorm Q.cs g ∧ SGX.Typ Q g e ∧ j % 2 = e.toNat ∧
    ∀ v ∈ verts (cpf Q.cs Q.chi), S v ∈ verts (cpf Q.cs Q.chi) ∧
      F74.xiRay Q.chi k ⟨ν, S v⟩ = SGX.tL c g (Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)) (F74.xiRay Q.chi k ⟨ν, v⟩)

/-- The theorem for reducible groups. For each component `i` there is a component `(π ^ n) i` in its cycle on which `T^r`, `r` the length of the cycle, is a map `S` with `IsRet`. Then the orbit complex of `T` on `CPF(W)` is pure and
Cohen-Macaulay over `ℤ`. -/
def UNIT_FANRED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (T : CPFVtx B → CPFVtx B) (π : Equiv.Perm (Σ a, D.J a)),
    Set.BijOn T ↑(verts (cpf cs χ)) ↑(verts (cpf cs χ)) → (∀ s ⊆ verts (cpf cs χ), (s ∈ cpf cs χ ↔ s.image T ∈ cpf cs χ)) →
    (∀ i : Σ a, D.J a, ∀ v ∈ verts (cpf (D.Q i.1).cs (D.Q i.1).chi), ∃ v' ∈ verts (cpf (D.Q (π i).1).cs (D.Q (π i).1).chi), T (D.emb i.1 i.2 v) = D.emb (π i).1 (π i).2 v') →
    (∀ i : Σ a, D.J a, ∃ (n : ℕ) (S : CPFVtx (D.Q ((π ^ n) i).1).B → CPFVtx (D.Q ((π ^ n) i).1).B), IsRet (D.Q ((π ^ n) i).1) S ∧
      ∀ v ∈ verts (cpf (D.Q ((π ^ n) i).1).cs (D.Q ((π ^ n) i).1).chi),
        T^[Function.minimalPeriod π i] (D.emb ((π ^ n) i).1 ((π ^ n) i).2 v) = D.emb ((π ^ n) i).1 ((π ^ n) i).2 (S v)) →
    IsPure (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T)

end FANRED

namespace FANRED

open F1 F16 F18 L85Cyc HXL85CYC PERMCM FANPERM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

/-- step 1 of the hand proof: one component -/
theorem ret_comp (Q : CoxFactor) {S : CPFVtx Q.B → CPFVtx Q.B} (h : IsRet Q S) : IsCM (orbitC (cpf Q.cs Q.chi) S) := by
  obtain ⟨k, hk, g, e, c, ν, j, -, hT, hj, hS⟩ := h
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨n, hn, m, hm⟩ := FANGAPA.ang_red Q.chi.order j
  refine (SGX.act_cm Q hω hk hT (j := n) (by omega) (c := c) (b := ν) (T := S) fun v hv => ⟨(hS v hv).1, ?_⟩).2
  rw [(hS v hv).2, hm, FANGAPA.tL_turn]; rfl

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ) {T : CPFVtx B → CPFVtx B}

/-- step 2 of the hand proof: the component `j` with its return map `S` -/
theorem one_row_iso (j : Cmp D) (r : ℕ) {S : CPFVtx (D.Q j.1).B → CPFVtx (D.Q j.1).B} (hS : IsRet (D.Q j.1) S)
    (hu : ∀ v ∈ verts (cp D j), T^[r] (em D j v) = em D j (S v)) : IsCM (orbitC (ovr (cpf cs χ) (comp D) {some j}) (T^[r])) := by
  have hm : ∀ v ∈ verts (cp D j), S v ∈ verts (cp D j) := by
    obtain ⟨k, -, g, e, c, ν, i, -, -, -, h⟩ := hS
    exact fun v hv => (h v hv).1
  rw [ovr_one]
  refine cm_orbit_image _ S _ (em D j) {x | x ∈ verts (cp D j)} (fun s hs v hv => vert_of' _ _ hs hv) (fun s hs v hv => hm v (vert_of' _ _ hs hv)) ?_
    (fun s hs v hv => hu v (vert_of' _ _ hs hv)) (ret_comp _ hS)
  intro x hx y hy e
  have := (data D).2.2.1 j x hx j y hy e
  simpa using this

end

/-- HAND PROOF.
1. One component. Let `k` be the component of the hypothesis, and let `S` be the map of the vertices of `CPF(W_k)` that is induced on the copy `ν` by `z ↦ ζ^j g z` or `z ↦ ζ^j g conj(z)`. The angle `πj/(h+2)` is, up to whole turns,
the angle of a natural number of the same parity (`FANGAPA.ang_red`). By the theorem on one component (`SGX.act_cm`) the orbit complex of `S` on `CPF(W_k)` is Cohen-Macaulay. In the form with the conjugation this is Theorem 6.8 (4).
In the complex linear form the fixed space is a complex space, each cone of the fixed fan has at most half of the real dimension as the number of the rays from each copy, and the lemma on the two halves of a sphere applies.
2. The embedding of `CPF(W_k)` into `CPF(W)` is one to one on the vertices and carries `S` to `T^r`. So the orbit complex of `T^r` on the faces over `k` is Cohen-Macaulay (`one_row_iso`).
3. Another component `i` of the cycle. Some power `T^n` maps the faces over `k` to the faces over `i` and commutes with `T^r`. So the orbit complex of `T^r` over `i` is Cohen-Macaulay (`FANPERM.move`).
4. The orbit complex of `T` on `CPF(W)` is the join over the cycles of `π` of the orbit complexes of `T^r` over one component of the cycle; so it is Cohen-Macaulay (`PERMCM.cm_all`). A Cohen-Macaulay complex is pure. QED
Steps 3 and 4 are the proof of `FANPERM` (Theorem 7.3), without a change.

FIDELITY. `D : Blocks cs χ` lists the irreducible components `i = (a, l)` with their models `D.Q a` and the embeddings `D.emb a l` of the vertices. `T` is an automorphism: a bijection of the vertices that keeps and reflects faces.
`π` is a permutation of the components, and `T` maps the vertices of `i` to vertices of `π i`; so it maps them onto these vertices. `Function.minimalPeriod π i` is the length of the cycle of `i`, and `(π ^ n) i` is the component of the
cycle for which the hypothesis is made. `IsRet Q S` says that `S` is induced on the copy `ν` by `z ↦ ζ^j g z` (`c = false`) or `z ↦ ζ^j g conj(z)` (`c = true`), `ζ = exp(πi/(h+2))`, `j ∈ ℤ`; `FANGAPA.IsNorm` says that `g` is an isometry
that normalises the group, and `SGX.Typ Q g e` says that `e = e(g)`. The choices `ν`, `c`, `j`, `g` can depend on the cycle. `T` is an arbitrary automorphism: no linear map of the whole space is supposed.
No hypothesis is added, and no published theorem is assumed. -/
theorem unitProof_FANRED : UNIT_FANRED := by
  intro B W _ _ M _ _ cs χ D T π hB hF hπ hrow
  have hS := setupT D hB hF hπ
  suffices h : IsCM (orbitC (cpf cs χ) T) from ⟨F10.isPure_of_isCM _ h, h⟩
  refine cm_all hS fun i r hr hi hd => ?_
  cases i with
  | none =>
    have : ovr (cpf cs χ) (comp D) {none} = {∅} := by
      ext s
      rw [mem_ovr, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, h⟩
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨j, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
        have := h _ hv
        rw [comp_em D j hx] at this
        simp at this
      · rintro rfl; exact ⟨(F16.CpfApi.cpf_isComplex _ _).1, by simp⟩
    rw [this]; exact cm_empty _
  | some i =>
    have hri : (π ^ r) i = i := by rw [opt_pow] at hi; exact Option.some_injective _ hi
    have hper : Function.minimalPeriod π i = r := by
      have h1 : Function.IsPeriodicPt π r i := by unfold Function.IsPeriodicPt Function.IsFixedPt; rw [Equiv.Perm.iterate_eq_pow]; exact hri
      have h2 := h1.minimalPeriod_le hr
      have h3 := h1.minimalPeriod_pos hr
      by_contra hne
      have h4 := hd _ (lt_of_le_of_ne h2 hne) 0 hr (by
        rw [opt_pow, opt_pow, ← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]; rfl)
      omega
    obtain ⟨m, S, hSr, hu⟩ := hrow i
    rw [hper] at hu
    have hrj : (π ^ r) ((π ^ m) i) = (π ^ m) i := by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hri]
    have hK := one_row_iso D (T := T) ((π ^ m) i) r hSr hu
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (π ^ n) ((π ^ m) i) = i := by
      refine ⟨(r - 1) * m, ?_⟩
      have hrm : ∀ t : ℕ, (π ^ (r * t)) i = i := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hri, ih]
      rw [← Equiv.Perm.mul_apply, ← pow_add, show (r - 1) * m + m = r * m by
        obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring]
      exact hrm m
    have := move D hS (some ((π ^ m) i)) n r (by rw [opt_pow, hrj]) hK
    rwa [opt_pow, hn] at this

end FANRED
