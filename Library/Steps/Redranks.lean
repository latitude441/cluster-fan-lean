/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Twrot
public import Library.Steps.Rotlinks
public import Library.Steps.Fanperm
public import Library.Steps.P1ps
public import Library.Steps.P1c75ars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace REDRANKS

open F1 F16 F18 ROTCM L85Cyc

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

section Statements

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/--
`T` is an automorphism of the complex `CPF(W)`, and `T` maps the vertices over the component `i` to vertices over the component `π i`. `R` holds exactly one component
of each cycle of `π`. For `c ∈ R`, with `r` the length of the cycle of `c`, the return map `T^r` acts on the complex of the component `c` as
`R^(k c) ∘ w c ∘ δ c` (first `δ c`): `δ c` a diagram automorphism of the model that keeps the colours, `w c` an element of its group, `R` its rotation. -/
structure IsCycRot (D : Blocks cs χ) (T : CPFVtx B → CPFVtx B) (π : Equiv.Perm (Σ a, D.J a)) (R : Finset (Σ a, D.J a))
    (δ : ∀ c : Σ a, D.J a, Equiv.Perm (D.Q c.1).B) (k : (Σ a, D.J a) → ℕ) (w : ∀ c : Σ a, D.J a, (D.Q c.1).G) : Prop where
  aut : IsSimpAut (cpf cs χ) T
  comps : ∀ i : Σ a, D.J a, ∀ v ∈ verts (cpf (D.Q i.1).cs (D.Q i.1).chi),
    ∃ v' ∈ verts (cpf (D.Q (π i).1).cs (D.Q (π i).1).chi), T (D.emb i.1 i.2 v) = D.emb (π i).1 (π i).2 v'
  reps : ∀ i, ∃! c, c ∈ R ∧ π.SameCycle c i
  diag : ∀ c ∈ R, IsColDiag (D.Q c.1) (δ c)
  ret : ∀ c ∈ R, ∀ v ∈ verts (cpf (D.Q c.1).cs (D.Q c.1).chi),
    T^[Function.minimalPeriod π c] (D.emb c.1 c.2 v) = D.emb c.1 c.2 (rowT (D.Q c.1).chi (k c, w c) (dact (δ c) v))

/-- `T` induces a map on the reduced homology `H~_(n-1)(K; ℤ)`, and the trace of this map is `t`; and, over `ℚ`, `T` gives a permutation `γ` of the vertices of `K`,
`γ` induces maps on the reduced rational homology of `K`, and the trace in degree `n - 1` (index `n`) is the same number `t`. -/
def TopTrace {V : Type} [LinearOrder V] (K : Finset (Finset V)) (T : V → V) (n : ℕ) (t : ℤ) : Prop :=
  ((∃ φ, ROTHOM.IndZ K ((n : ℤ) - 1) T φ) ∧ ∀ φ, ROTHOM.IndZ K ((n : ℤ) - 1) T φ → LinearMap.trace ℤ _ φ = t) ∧
  (∃ γ : Equiv.Perm (ROTHOM.Vs K), ∀ v, (γ v).1 = T v.1) ∧
  ∀ γ : Equiv.Perm (ROTHOM.Vs K), (∀ v, (γ v).1 = T v.1) →
    (∃ φ, ROTHOM.IndMap K γ φ) ∧ ∀ φ, ROTHOM.IndMap K γ φ → LinearMap.trace ℚ _ (φ n) = (t : ℚ)

/-- w_c δ_c x = exp(2 π i k_c/(h_c + 2)) x }`, `h_c` the Coxeter number of the component `c`.
The orbit complex of `T` on `CPF(W)` is pure and Cohen-Macaulay over `ℤ` of dimension `s - 1`, `s` the sum of the `s_c` over `c ∈ R` (one component for each cycle);
`N` is the product of the `(h_c + 1)^(s_c)` over `c ∈ R`. -/
def RANKS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (T : CPFVtx B → CPFVtx B) (π : Equiv.Perm (Σ a, D.J a)) (R : Finset (Σ a, D.J a))
    (δ : ∀ c : Σ a, D.J a, Equiv.Perm (D.Q c.1).B) (k : (Σ a, D.J a) → ℕ) (w : ∀ c : Σ a, D.J a, (D.Q c.1).G),
    IsCycRot D T π R δ k w →
      ROTLINKS.CMR (orbitC (cpf cs χ) T) (∑ c ∈ R, TWROT.mult (D.Q c.1) (δ c) (k c) (w c))
        (∏ c ∈ R, ((D.Q c.1).chi.order + 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))

def TRACES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (T : CPFVtx B → CPFVtx B) (π : Equiv.Perm (Σ a, D.J a)) (R : Finset (Σ a, D.J a))
    (δ : ∀ c : Σ a, D.J a, Equiv.Perm (D.Q c.1).B) (k : (Σ a, D.J a) → ℕ) (w : ∀ c : Σ a, D.J a, (D.Q c.1).G),
    IsCycRot D T π R δ k w →
      (IsCM (cpf cs χ) ∧ dim (cpf cs χ) = (Fintype.card B : ℤ) - 1) ∧
      TopTrace (cpf cs χ) T (Fintype.card B)
        ((-1) ^ (Fintype.card B + ∑ c ∈ R, TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) *
          ∏ c ∈ R, (((D.Q c.1).chi.order : ℤ) + 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))

/-- Then `t_c` is the trace of the return map on the top homology of the complex of the component `c`, and the trace of `T` on the top homology
of `CPF(W)` is the product over `c ∈ R` of `(-1)^((r_c - 1) n_c) t_c`. The first factor is the sign of the cyclic exchange of the `r_c` equal join factors. -/
def EXCHANGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (T : CPFVtx B → CPFVtx B) (π : Equiv.Perm (Σ a, D.J a)) (R : Finset (Σ a, D.J a))
    (δ : ∀ c : Σ a, D.J a, Equiv.Perm (D.Q c.1).B) (k : (Σ a, D.J a) → ℕ) (w : ∀ c : Σ a, D.J a, (D.Q c.1).G),
    IsCycRot D T π R δ k w →
      (∀ c ∈ R, TopTrace (cpf (D.Q c.1).cs (D.Q c.1).chi) (fun v => rowT (D.Q c.1).chi (k c, w c) (dact (δ c) v)) (Fintype.card (D.Q c.1).B)
        ((-1) ^ (Fintype.card (D.Q c.1).B + TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) * (((D.Q c.1).chi.order : ℤ) + 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))) ∧
      TopTrace (cpf cs χ) T (Fintype.card B)
        (∏ c ∈ R, ((-1) ^ ((Function.minimalPeriod π c - 1) * Fintype.card (D.Q c.1).B) *
          ((-1) ^ (Fintype.card (D.Q c.1).B + TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) * (((D.Q c.1).chi.order : ℤ) + 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))))

/-- On the component `(a, k)` the map `T` acts first as `R^(j a k) ∘ u a k ∘ ε a k` (first `ε a k`), then it
sends the vertex `v` of the component `(a, k)` to the same vertex `v` of the component `(a, p a k)`. -/
def IsPermRot (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (j : ∀ a, D.J a → ℕ) (u : ∀ a, D.J a → (D.Q a).G) (ε : ∀ a, D.J a → Equiv.Perm (D.Q a).B)
    (T : CPFVtx B → CPFVtx B) : Prop :=
  ∀ a k, ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi), T (D.emb a k v) = D.emb a (p a k) (rowT (D.Q a).chi (j a k, u a k) (dact (ε a k) v))

/-- the linear map `x ↦ u ε x` of `V = ℝ^(nodes of Q)` -/
noncomputable def linU (Q : CoxFactor) (ε : Equiv.Perm Q.B) (u : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (F16.CoxeterSystem.geometricRepresentation Q.cs u : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ∘ₗ Finsupp.lmapDomain ℝ ℝ ε

/-- the product of the first `m` linear maps along the cycle of the copy `k` of the model `a`; the map at `k` is the first one -/
noncomputable def cycLin (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (u : ∀ a, D.J a → (D.Q a).G) (ε : ∀ a, D.J a → Equiv.Perm (D.Q a).B)
    (a : D.A) (k : D.J a) : ℕ → ((D.Q a).B →₀ ℝ) →ₗ[ℝ] ((D.Q a).B →₀ ℝ)
  | 0 => LinearMap.id
  | m + 1 => linU (D.Q a) (ε a ((p a ^ m) k)) (u a ((p a ^ m) k)) ∘ₗ cycLin D p u ε a k m

/-- `s` for the cycle of the copy `k` of the model `a`, `r` its length: the complex dimension of `{ x ∈ V_a ⊗ ℂ : g x = exp(2 π i J/(h_a + 2)) x }`, where `g` is the product of the
`r` linear maps `u ε` along the cycle and `J` the sum of the `r` exponents `j` along the cycle -/
noncomputable def cycleS (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (j : ∀ a, D.J a → ℕ) (u : ∀ a, D.J a → (D.Q a).G) (ε : ∀ a, D.J a → Equiv.Perm (D.Q a).B)
    (c : Σ a, D.J a) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (cycLin D p u ε c.1 c.2 (Function.minimalPeriod (p c.1) c.2)))
    (Complex.exp (2 * Real.pi * Complex.I * (∑ m ∈ Finset.range (Function.minimalPeriod (p c.1) c.2), j c.1 ((p c.1 ^ m) c.2) : ℕ) / ((D.Q c.1).chi.order + 2))))

/-- for every permutation `p` of the copies of each model and all data `j`, `u`, `ε` (each `ε` a diagram automorphism that keeps the colours), a permuted map
`T` exists; -/
def EXPLICIT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (p : ∀ a, Equiv.Perm (D.J a)) (j : ∀ a, D.J a → ℕ) (u : ∀ a, D.J a → (D.Q a).G) (ε : ∀ a, D.J a → Equiv.Perm (D.Q a).B),
    (∀ a k, IsColDiag (D.Q a) (ε a k)) →
    (∃ T, IsPermRot D p j u ε T) ∧
    ∀ T, IsPermRot D p j u ε T → ∀ R : Finset (Σ a, D.J a), (∀ i, ∃! c, c ∈ R ∧ Equiv.Perm.SameCycle (Equiv.sigmaCongrRight p) c i) →
      ROTLINKS.CMR (orbitC (cpf cs χ) T) (∑ c ∈ R, cycleS D p j u ε c) (∏ c ∈ R, ((D.Q c.1).chi.order + 1) ^ cycleS D p j u ε c) ∧
      TopTrace (cpf cs χ) T (Fintype.card B)
        ((-1) ^ (Fintype.card B + ∑ c ∈ R, cycleS D p j u ε c) * ∏ c ∈ R, (((D.Q c.1).chi.order : ℤ) + 1) ^ cycleS D p j u ε c)

def UNIT_REDRANKS : Prop := RANKS ∧ TRACES ∧ EXCHANGE ∧ EXPLICIT

end Statements

end REDRANKS

/-! Part 2: the trace of an automorphism on the top homology of a Cohen-Macaulay complex -/

namespace REDRANKS

open F1 F16 F18 ROTCM ROTHOM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Gen

variable {V : Type} [LinearOrder V]

/-- the trace on the top homology is, up to the sign `-(-1)^n`, the reduced Euler number of the orbit complex -/
theorem topTrace_orbit {K : Finset (Finset V)} (hK : IsComplex K) (hCM : IsCM K) {n : ℕ} (hd : dim K = (n : ℤ) - 1) {T : V → V} (hT : IsSimpAut K T) :
    TopTrace K T n ((-1) ^ n * -LCTRE.rchi (orbitC K T)) := by
  have key : ∀ γ : Equiv.Perm (Vs K), (∀ v, (γ v).1 = T v.1) →
      (∀ σ ∈ Xs K, σ.map γ.toEmbedding ∈ Xs K) ∧ LCTRO.rchiK (Xs K) γ = ((LCTRE.rchi (orbitC K T) : ℤ) : ℚ) := by
    intro γ hγ
    constructor
    · intro σ hσ
      rw [mem_Xs] at hσ ⊢
      have e : (σ.map γ.toEmbedding).map (Function.Embedding.subtype (· ∈ verts K)) = (σ.map (Function.Embedding.subtype (· ∈ verts K))).image T := by
        ext x
        simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.subtype_apply, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ⟨a, ha, rfl⟩, (hγ a).symm⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨γ a, ⟨a, ha, rfl⟩, hγ a⟩
      rw [e]
      exact (hT.2 _ (sub_verts' hK hσ)).1 hσ
    · have h := rchiK_abs (X := Xs K) (g := γ) (Y := K) (𝒯 := ∅) (T := T) (U := fun v : Vs K => {v.1}) hK (Xs_isCx hK)
        (fun A => by
          rw [mem_Xs]
          have e : A.map (Function.Embedding.subtype (· ∈ verts K)) = A.biUnion fun v : Vs K => ({v.1} : Finset V) := by
            ext x; simp [eq_comm]
          rw [e])
        (fun a => Finset.singleton_nonempty _)
        (fun a b v ha hb => Subtype.ext ((Finset.mem_singleton.1 ha).symm.trans (Finset.mem_singleton.1 hb)))
        (fun s hs _ v hv => ⟨⟨v, sub_verts' hK hs hv⟩, Finset.mem_singleton_self v, Finset.singleton_subset_iff.2 hv⟩)
        (fun A _ T hT => absurd hT (Set.notMem_empty T))
        (fun a => by rw [Finset.image_singleton, hγ])
      rwa [Set.empty_union, orbitS_singleton] at h
  have hex : ∃ γ : Equiv.Perm (Vs K), ∀ v, (γ v).1 = T v.1 := by
    refine ⟨Equiv.ofBijective (fun v : Vs K => (⟨T v.1, hT.1.mapsTo v.2⟩ : Vs K)) ⟨fun a b e => ?_, fun b => ?_⟩, fun v => rfl⟩
    · exact Subtype.ext (hT.1.injOn a.2 b.2 (congrArg Subtype.val e))
    · obtain ⟨a, ha, e⟩ := hT.1.surjOn b.2
      exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  have hQ : ∀ γ : Equiv.Perm (Vs K), (∀ v, (γ v).1 = T v.1) →
      (∃ φ, IndMap K γ φ) ∧ ∀ φ, IndMap K γ φ → LinearMap.trace ℚ _ (φ n) = (((-1) ^ n * -LCTRE.rchi (orbitC K T) : ℤ) : ℚ) := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := key γ hγ
    obtain ⟨h3, h4⟩ := trace_top hK hCM hd γ h1
    refine ⟨h3, fun φ hφ => ?_⟩
    rw [h4 φ hφ, h2]
    push_cast
    ring
  refine ⟨?_, hex, hQ⟩
  obtain ⟨γ, hγ⟩ := hex
  obtain ⟨⟨φQ, hφQ⟩, h4⟩ := hQ γ hγ
  obtain ⟨h5, h6⟩ := trace_ZQ hK hd T γ hγ (key γ hγ).1 φQ hφQ
  refine ⟨h5, fun φ hφ => ?_⟩
  have h7 := (h6 φ hφ).trans (h4 φQ hφQ)
  exact_mod_cast h7

end Gen

end REDRANKS

/-! Part 3: the orbit complex over the components -/

namespace REDRANKS

open F1 F16 F18 ROTCM L85Cyc HXL85CYC PERMCM FANPERM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

/-- a row of one component: Cohen-Macaulay, the signed number of its faces, the largest face -/
theorem cnt_row (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) (k : ℕ) (w : Q.G) :
    IsCM (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) ∧
    ROTLINKS.Cnt (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) ((-(Q.chi.order : ℤ) - 1) ^ TWROT.mult Q δ k w) (TWROT.mult Q δ k w) := by
  obtain ⟨⟨-, h1, h2⟩, h3, -⟩ := TWROT.extrows_proof Q δ hδ k w
  refine ⟨h1, ?_⟩
  have h4 := ROTLINKS.cnt_self (K := orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) ⟨∅, h1.1.1⟩
  have h5 : (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)).sup Finset.card = TWROT.mult Q δ k w := by
    unfold dim at h2; omega
  rw [h3, neg_neg, h5] at h4
  exact h4

section Opt

variable {I : Type} [DecidableEq I] [Finite I] {π : Equiv.Perm I}

omit [DecidableEq I] [Finite I] in
theorem optC_pow (n : ℕ) (i : I) : (π.optionCongr ^ n) (some i) = some ((π ^ n) i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl

omit [DecidableEq I] [Finite I] in
theorem optC_period (i : I) : Function.minimalPeriod π.optionCongr (some i) = Function.minimalPeriod π i := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, optC_pow, Option.some_inj]

omit [DecidableEq I] in
theorem optC_same (i j : I) : Equiv.Perm.SameCycle π.optionCongr (some i) (some j) ↔ π.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    rw [optC_pow] at hn
    exact ⟨n, by rw [zpow_natCast]; exact Option.some_injective _ hn⟩
  · intro h
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    exact ⟨n, by rw [zpow_natCast, optC_pow, hn]⟩

omit [DecidableEq I] in
theorem optC_none (i : I) : ¬ Equiv.Perm.SameCycle π.optionCongr (some i) none := by
  intro h
  obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
  rw [optC_pow] at hn
  exact Option.some_ne_none _ hn

omit [DecidableEq I] in
/-- the representatives, with the extra value `none` -/
theorem optC_reps {R : Finset I} (hR : ∀ i, ∃! c, c ∈ R ∧ π.SameCycle c i) :
    ∀ i : Option I, ∃! c, c ∈ Finset.insertNone R ∧ Equiv.Perm.SameCycle π.optionCongr c i := by
  rintro (_ | i)
  · refine ⟨none, ⟨Finset.none_mem_insertNone, Equiv.Perm.SameCycle.refl _ _⟩, ?_⟩
    rintro (_ | c) ⟨-, hc⟩
    · rfl
    · exact absurd hc (optC_none c)
  · obtain ⟨c, ⟨h1, h2⟩, h3⟩ := hR i
    refine ⟨some c, ⟨Finset.some_mem_insertNone.2 h1, (optC_same c i).2 h2⟩, ?_⟩
    rintro (_ | c') ⟨h4, h5⟩
    · exact absurd h5.symm (optC_none i)
    · exact congrArg some (h3 c' ⟨Finset.some_mem_insertNone.1 h4, (optC_same c' i).1 h5⟩)

end Opt

section Comp

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ) {T : CPFVtx B → CPFVtx B} {π : Equiv.Perm (Cmp D)}

/-- the return map on one component -/
theorem comp_row (i : Cmp D) (r : ℕ) {δ : Equiv.Perm (D.Q i.1).B} (hδ : IsColDiag (D.Q i.1) δ) (k : ℕ) (w : (D.Q i.1).G)
    (hu : ∀ v ∈ verts (cp D i), T^[r] (em D i v) = em D i (rowT (D.Q i.1).chi (k, w) (dact δ v))) :
    IsCM (orbitC (ovr (cpf cs χ) (comp D) {some i}) (T^[r])) ∧
    ROTLINKS.Cnt (orbitC (ovr (cpf cs χ) (comp D) {some i}) (T^[r])) ((-((D.Q i.1).chi.order : ℤ) - 1) ^ TWROT.mult (D.Q i.1) δ k w)
      (TWROT.mult (D.Q i.1) δ k w) := by
  rw [ovr_one]
  have hR : ∀ s ∈ cp D i, ∀ v ∈ s, v ∈ {x | x ∈ verts (cp D i)} := fun s hs v hv => vert_of' _ _ hs hv
  have hTR : ∀ s ∈ cp D i, ∀ v ∈ s, rowT (D.Q i.1).chi (k, w) (dact δ v) ∈ {x | x ∈ verts (cp D i)} := fun s hs v hv =>
    (TWN.autT hδ k w).1.mapsTo (vert_of' _ _ hs hv)
  have hinj : Set.InjOn (em D i) {x | x ∈ verts (cp D i)} := by
    intro x hx y hy e
    have := (data D).2.2.1 i x hx i y hy e
    simpa using this
  have hc : ∀ s ∈ cp D i, ∀ v ∈ s, T^[r] (em D i v) = em D i (rowT (D.Q i.1).chi (k, w) (dact δ v)) := fun s hs v hv => hu v (vert_of' _ _ hs hv)
  obtain ⟨h1, h2⟩ := cnt_row (D.Q i.1) hδ k w
  exact ⟨cm_orbit_image _ (fun v => rowT (D.Q i.1).chi (k, w) (dact δ v)) _ (em D i) _ hR hTR hinj hc h1,
    ROTLINKS.cnt_orbit_image _ (fun v => rowT (D.Q i.1).chi (k, w) (dact δ v)) _ (em D i) _ hR hTR hinj hc h2⟩

theorem ovr_none : ovr (cpf cs χ) (comp D) {none} = {∅} := by
  ext s
  rw [mem_ovr, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, h⟩
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
    have := h _ hv
    rw [comp_em D i hx] at this
    simp at this
  · rintro rfl; exact ⟨(F16.CpfApi.cpf_isComplex _ _).1, by simp⟩

/-- the orbit complex of `T`: Cohen-Macaulay, the signed number of its faces, the largest face -/
theorem cyc_all {R : Finset (Σ a, D.J a)} {δ : ∀ c : Σ a, D.J a, Equiv.Perm (D.Q c.1).B} {k : (Σ a, D.J a) → ℕ} {w : ∀ c : Σ a, D.J a, (D.Q c.1).G}
    (h : IsCycRot D T π R δ k w) :
    IsCM (orbitC (cpf cs χ) T) ∧
    ROTLINKS.Cnt (orbitC (cpf cs χ) T) (∏ c ∈ R, (-((D.Q c.1).chi.order : ℤ) - 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))
      (∑ c ∈ R, TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) := by
  have hS := setupT D h.aut.1 h.aut.2 h.comps
  have hrow : ∀ c ∈ R, _ := fun c hc => comp_row D (T := T) c (Function.minimalPeriod π c) (h.diag c hc) (k c) (w c) (h.ret c hc)
  constructor
  · refine cm_all hS fun i r hr hi hd => ?_
    cases i with
    | none => rw [ovr_none]; exact cm_empty _
    | some i =>
      obtain ⟨c, ⟨hc, hci⟩, -⟩ := h.reps i
      obtain ⟨n, -, hn⟩ := hci.exists_pow_eq'
      have hri : (π ^ r) i = i := by rw [optC_pow] at hi; exact Option.some_injective _ hi
      have hper : Function.minimalPeriod π i = r := by
        have h1 : Function.IsPeriodicPt π r i := by unfold Function.IsPeriodicPt Function.IsFixedPt; rw [Equiv.Perm.iterate_eq_pow]; exact hri
        have h2 := h1.minimalPeriod_le hr
        have h3 := h1.minimalPeriod_pos hr
        by_contra hne
        have h4 := hd _ (lt_of_le_of_ne h2 hne) 0 hr (by
          rw [optC_pow, optC_pow, ← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]; rfl)
        omega
      have hpc : Function.minimalPeriod π c = r := by
        rw [← hper, ← hn, ← Equiv.Perm.iterate_eq_pow]
        exact (Function.minimalPeriod_apply_iterate (Function.Injective.mem_periodicPts π.injective c) n).symm
      have hK := (hrow c hc).1
      rw [hpc] at hK
      have hrc : (π ^ r) c = c := by rw [← hpc, ← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod
      have := move D hS (some c) n r (by rw [optC_pow, hrc]) hK
      rwa [optC_pow, hn] at this
  · have h1 := ROTLINKS.cnt_all hS
      (fun i => match i with | none => 1 | some c => (-((D.Q c.1).chi.order : ℤ) - 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))
      (fun i => match i with | none => 0 | some c => TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) _ Finset.univ (Finset.insertNone R) rfl
      (fun _ _ => Finset.mem_univ _) (Finset.subset_univ _) (fun i _ => optC_reps h.reps i) (by
        rintro (_ | c) hc
        · rw [ovr_none]; exact ROTLINKS.cnt_empty _
        · rw [optC_period]; exact (hrow c (Finset.some_mem_insertNone.1 hc)).2)
    have hu : ovr (cpf cs χ) (comp D) Finset.univ = cpf cs χ := by
      ext s; rw [mem_ovr]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Finset.mem_univ _⟩⟩
    rw [hu, Finset.prod_insertNone, Finset.sum_insertNone, one_mul, zero_add] at h1
    exact h1

/-- the signed product -/
theorem signed_prod_cycles {I : Type} (R : Finset I) (g : I → ℕ) (s : I → ℕ) :
    ∏ c ∈ R, (-(g c : ℤ) - 1) ^ s c = (-1) ^ (∑ c ∈ R, s c) * ∏ c ∈ R, ((g c : ℤ) + 1) ^ s c := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← mul_pow]; congr 1; ring

include D in
/-- `CPF(W)` is Cohen-Macaulay of dimension `n - 1`, for `W` reducible or not, also without a node -/
theorem cpf_cm : IsCM (cpf cs χ) ∧ dim (cpf cs χ) = (Fintype.card B : ℤ) - 1 := by
  rcases isEmpty_or_nonempty B with hB | hB
  · have h0 : cpf cs χ = {∅} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨(F16.CpfApi.cpf_isComplex _ _).1, fun s hs => ?_⟩
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
      obtain ⟨b⟩ := (D.Q i.1).irr.1
      exact hB.elim (D.e i.1 i.2 b)
    rw [h0, Fintype.card_eq_zero]
    refine ⟨cm_point, ?_⟩
    unfold dim
    simp
  · obtain ⟨h1, h2⟩ := P1PS.unitProof_P1PS.1 B W M cs hB χ
    exact ⟨HXP1C75AAux.isCM_of_shellable _ h1, by omega⟩

end Comp

theorem ranks_proof : RANKS := by
  intro B W _ _ M _ _ cs χ D T π R δ k w h
  obtain ⟨h1, h2⟩ := cyc_all D h
  refine ROTLINKS.cmr_of_cnt h1 ?_
  rw [signed_prod_cycles] at h2
  push_cast
  exact h2

theorem traces_proof : TRACES := by
  intro B W _ _ M _ _ cs χ D T π R δ k w h
  obtain ⟨-, h2⟩ := cyc_all D h
  obtain ⟨h3, h4⟩ := cpf_cm D
  refine ⟨⟨h3, h4⟩, ?_⟩
  have h5 := topTrace_orbit (F16.CpfApi.cpf_isComplex cs χ) h3 h4 h.aut
  rw [ROTLINKS.rchi_cnt h2, neg_neg, signed_prod_cycles, ← mul_assoc, ← pow_add] at h5
  exact h5

end REDRANKS

/-! Part 4: the sign of the exchange of the join factors -/

namespace REDRANKS

open F1 F16 F18 ROTCM L85Cyc HXL85CYC PERMCM FANPERM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

theorem cpf_dimQ (Q : CoxFactor) : IsCM (cpf Q.cs Q.chi) ∧ dim (cpf Q.cs Q.chi) = (Fintype.card Q.B : ℤ) - 1 := by
  obtain ⟨h1, h2⟩ := P1PS.unitProof_P1PS.1 Q.B Q.G Q.M Q.cs Q.irr.1 Q.chi
  exact ⟨HXP1C75AAux.isCM_of_shellable _ h1, by omega⟩

/-- the trace of a return map on the complex of its component -/
theorem row_trace (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) (k : ℕ) (w : Q.G) :
    TopTrace (cpf Q.cs Q.chi) (fun v => rowT Q.chi (k, w) (dact δ v)) (Fintype.card Q.B)
      ((-1) ^ (Fintype.card Q.B + TWROT.mult Q δ k w) * ((Q.chi.order : ℤ) + 1) ^ TWROT.mult Q δ k w) := by
  have h := topTrace_orbit (F16.CpfApi.cpf_isComplex Q.cs Q.chi) (cpf_dimQ Q).1 (cpf_dimQ Q).2 (TWN.autT hδ k w)
  rw [ROTLINKS.rchi_cnt (cnt_row Q hδ k w).2, neg_neg] at h
  have e : (-1 : ℤ) ^ Fintype.card Q.B * (-(Q.chi.order : ℤ) - 1) ^ TWROT.mult Q δ k w =
      (-1) ^ (Fintype.card Q.B + TWROT.mult Q δ k w) * ((Q.chi.order : ℤ) + 1) ^ TWROT.mult Q δ k w := by
    rw [pow_add, mul_assoc, ← mul_pow]; congr 2; ring
  rwa [e] at h

/-- a sum of a function that is constant on the cycles of a permutation -/
theorem sum_cycles {I : Type} [Fintype I] [DecidableEq I] (π : Equiv.Perm I) (R : Finset I) (hR : ∀ i, ∃! c, c ∈ R ∧ π.SameCycle c i) (f : I → ℕ)
    (hf : ∀ i, f (π i) = f i) : ∑ i, f i = ∑ c ∈ R, Function.minimalPeriod π c * f c := by
  classical
  have hpow : ∀ (n : ℕ) (i : I), f ((π ^ n) i) = f i := by
    intro n i
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  choose g hg hu using hR
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := R) (g := g) (fun i _ => (hg i).1)]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h1 : (Finset.univ.filter fun i => g i = c) = (Finset.range (Function.minimalPeriod π c)).image fun n => (π ^ n) c := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, rfl⟩
      obtain ⟨n, -, hn⟩ := (hg i).2.exists_pow_eq'
      have hper := Function.Injective.mem_periodicPts π.injective (g i)
      refine ⟨n % Function.minimalPeriod π (g i), Finset.mem_range.2 (Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)), ?_⟩
      rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
    · rintro ⟨n, -, rfl⟩
      exact ⟨Finset.mem_univ _, ((hu ((π ^ n) c)) c ⟨hc, ⟨n, by rw [zpow_natCast]⟩⟩).symm⟩
  rw [h1, Finset.sum_image fun a ha b hb e => by
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at e
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e]
  simp only [hpow]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

section Card

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ) {T : CPFVtx B → CPFVtx B} {π : Equiv.Perm (Cmp D)}

/-- components of one cycle have the same number of nodes -/
theorem cycRank_le (h1 : IsSimpAut (cpf cs χ) T) (h2 : ∀ i : Cmp D, ∀ v ∈ verts (cp D i), ∃ v' ∈ verts (cp D (π i)), T (em D i v) = em D (π i) v') (i : Cmp D) :
    Fintype.card (D.Q i.1).B ≤ Fintype.card (D.Q (π i).1).B := by
  have hS := setupT D h1.1 h1.2 h2
  obtain ⟨s, hs, hc⟩ := Finset.exists_mem_eq_sup (cp D i) ⟨∅, (F16.CpfApi.cpf_isComplex _ _).1⟩ Finset.card
  have hd := (cpf_dimQ (D.Q i.1)).2
  have hd' := (cpf_dimQ (D.Q (π i).1)).2
  change (((cp D i).sup Finset.card : ℕ) : ℤ) - 1 = _ at hd
  change (((cp D (π i)).sup Finset.card : ℕ) : ℤ) - 1 = _ at hd'
  have hsi : (s.image (em D i)).card = s.card := Finset.card_image_of_injOn fun x hx y hy e => by
    have := (data D).2.2.1 i x (vert_of' _ _ hs hx) i y (vert_of' _ _ hs hy) e
    simpa using this
  have hf := em_face D i hs
  have hsT : ((s.image (em D i)).image T).card = s.card := by
    rw [← hsi]
    exact Finset.card_image_of_injOn fun x hx y hy e => hS.inj _ hf _ hf x hx y hy e
  have h3 : (s.image (em D i)).image T ∈ ovr (cpf cs χ) (comp D) {some (π i)} := by
    refine mem_ovr.2 ⟨hS.face _ hf, fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [hS.ovr _ hf x hx]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [comp_em D i (vert_of' _ _ hs hy)]
    exact Finset.mem_singleton_self _
  rw [ovr_one] at h3
  obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h3
  have h4 : s.card ≤ t.card := by rw [← hsT, ← e]; exact Finset.card_image_le
  have h5 : t.card ≤ (cp D (π i)).sup Finset.card := Finset.le_sup (f := Finset.card) ht
  omega

theorem cycRank_eq (h1 : IsSimpAut (cpf cs χ) T) (h2 : ∀ i : Cmp D, ∀ v ∈ verts (cp D i), ∃ v' ∈ verts (cp D (π i)), T (em D i v) = em D (π i) v') (i : Cmp D) :
    Fintype.card (D.Q (π i).1).B = Fintype.card (D.Q i.1).B := by
  have h3 : ∑ i : Cmp D, Fintype.card (D.Q i.1).B = ∑ i : Cmp D, Fintype.card (D.Q (π i).1).B :=
    (Equiv.sum_comp π fun i : Cmp D => Fintype.card (D.Q i.1).B).symm
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ => cycRank_le D h1 h2 i).1 h3 i (Finset.mem_univ i)).symm

/-- the nodes of `W` are the nodes of its components -/
theorem nodes_eq_sum : Fintype.card B = ∑ i : Cmp D, Fintype.card (D.Q i.1).B := by
  rw [← Fintype.card_sigma]
  refine (Fintype.card_of_bijective (f := fun z : Σ i : Cmp D, (D.Q i.1).B => D.e z.1.1 z.1.2 z.2) ⟨?_, fun b => ?_⟩).symm
  · rintro ⟨⟨a, k⟩, i⟩ ⟨⟨a', k'⟩, i'⟩ e
    have h := D.inj _ _ _ _ _ _ e
    obtain rfl : a = a' := congrArg Sigma.fst h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨a, k, i, e⟩ := D.cov b
    exact ⟨⟨⟨a, k⟩, i⟩, e⟩

end Card

theorem exchange_proof : EXCHANGE := by
  intro B W _ _ M _ _ cs χ D T π R δ k w h
  refine ⟨fun c hc => row_trace _ (h.diag c hc) _ _, ?_⟩
  have h1 := (traces_proof B W M cs χ D T π R δ k w h).2
  have h2 : Fintype.card B = ∑ c ∈ R, Function.minimalPeriod π c * Fintype.card (D.Q c.1).B := by
    rw [nodes_eq_sum D]
    exact sum_cycles π R h.reps _ (cycRank_eq D h.aut h.comps)
  have h3 : ∏ c ∈ R, ((-1 : ℤ) ^ ((Function.minimalPeriod π c - 1) * Fintype.card (D.Q c.1).B) *
      ((-1) ^ (Fintype.card (D.Q c.1).B + TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) *
        (((D.Q c.1).chi.order : ℤ) + 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c))) =
      (-1) ^ (Fintype.card B + ∑ c ∈ R, TWROT.mult (D.Q c.1) (δ c) (k c) (w c)) *
        ∏ c ∈ R, (((D.Q c.1).chi.order : ℤ) + 1) ^ TWROT.mult (D.Q c.1) (δ c) (k c) (w c) := by
    rw [h2, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hp : 0 < Function.minimalPeriod π c := Function.minimalPeriod_pos_of_mem_periodicPts (Function.Injective.mem_periodicPts π.injective c)
    obtain ⟨r, hr⟩ : ∃ r, Function.minimalPeriod π c = r + 1 := ⟨Function.minimalPeriod π c - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
    congr 2; ring
  rw [h3]
  exact h1

end REDRANKS

/-! Part 5: the permuted map in explicit form -/

namespace REDRANKS

open F1 F16 F18 ROTCM L85Cyc HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

/-- two maps `R^j ∘ u ∘ ε` compose to one of the same form; the exponents add and the linear maps `u ε` multiply -/
theorem row_comp (Q : CoxFactor) {ε Δ : Equiv.Perm Q.B} (hε : IsColDiag Q ε) (hΔ : IsColDiag Q Δ) (j J : ℕ) (u z : Q.G) :
    ∃ z' : Q.G, linU Q (ε * Δ) z' = linU Q ε u ∘ₗ linU Q Δ z ∧ ∀ v ∈ verts (cpf Q.cs Q.chi),
      rowT Q.chi (j, u) (dact ε (rowT Q.chi (J, z) (dact Δ v))) = rowT Q.chi (J + j, z') (dact (ε * Δ) v) := by
  let _ : Fintype Q.G := Fintype.ofFinite _
  obtain ⟨φ, hφ⟩ := RT.exists_phi Q.cs hε.1
  refine ⟨u * φ z, ?_, fun v hv => ?_⟩
  · refine LinearMap.ext fun y => ?_
    change F16.CoxeterSystem.geometricRepresentation Q.cs (u * φ z) (Finsupp.mapDomain (ε * Δ) y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain ε (F16.CoxeterSystem.geometricRepresentation Q.cs z (Finsupp.mapDomain Δ y)))
    have h : Finsupp.mapDomain ε (F16.CoxeterSystem.geometricRepresentation Q.cs z (Finsupp.mapDomain Δ y)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (φ z) (Finsupp.mapDomain ε (Finsupp.mapDomain Δ y)) :=
      RT.phi_act (χ := Q.chi) hε.1 hε.2 hφ z (Finsupp.mapDomain Δ y)
    rw [h, ← F16.Glue.geometricRepresentation_mul_apply, ← Finsupp.mapDomain_comp]
    rfl
  · have h1 := F52.Shared.dact_mem_verts Q hΔ hv
    have h2 := F52.Shared.act_mem_verts Q z h1
    have h3 := F52.Shared.dact_mem_verts Q hε h1
    change (Rx Q.chi)^[j] (act Q.cs u (dact ε ((Rx Q.chi)^[J] (act Q.cs z (dact Δ v))))) = (Rx Q.chi)^[J + j] (act Q.cs (u * φ z) (dact (ε * Δ) v))
    rw [F52.Shared.dact_rx_iter Q hε _ h2, TWN.dact_actφ hε hφ, ← F56.Rot.iterate_rx_act Q u _ (F52.Shared.act_mem_verts Q _ h3), ← F52.Shared.act_mul,
      ← F52.Shared.dact_mul, ← Function.iterate_add_apply, Nat.add_comm]

section Expl

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ) {p : ∀ a, Equiv.Perm (D.J a)} {j : ∀ a, D.J a → ℕ} {u : ∀ a, D.J a → (D.Q a).G} {ε : ∀ a, D.J a → Equiv.Perm (D.Q a).B}
variable {T : CPFVtx B → CPFVtx B}

/-- the permuted maps exist -/
theorem exists_permRot (p : ∀ a, Equiv.Perm (D.J a)) (j : ∀ a, D.J a → ℕ) (u : ∀ a, D.J a → (D.Q a).G) (ε : ∀ a, D.J a → Equiv.Perm (D.Q a).B) :
    ∃ T, IsPermRot D p j u ε T := by
  classical
  let good : CPFVtx B → (Σ i : Cmp D, CPFVtx (D.Q i.1).B) → Prop := fun v z => z.2 ∈ verts (cp D z.1) ∧ em D z.1 z.2 = v
  let g : (Σ i : Cmp D, CPFVtx (D.Q i.1).B) → CPFVtx B := fun z =>
    D.emb z.1.1 (p z.1.1 z.1.2) (rowT (D.Q z.1.1).chi (j z.1.1 z.1.2, u z.1.1 z.1.2) (dact (ε z.1.1 z.1.2) z.2))
  refine ⟨fun v => if h : ∃ z, good v z then g h.choose else v, fun a k v hv => ?_⟩
  have h : ∃ z, good (D.emb a k v) z := ⟨⟨⟨a, k⟩, v⟩, hv, rfl⟩
  simp only
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have h3 := (data D).2.2.1 _ _ h1 ⟨a, k⟩ v hv h2
  have h4 : h.choose = ⟨⟨a, k⟩, v⟩ := h3
  rw [h4]

/-- a permuted map is an automorphism of the complex -/
theorem permRot_aut (hε : ∀ a k, IsColDiag (D.Q a) (ε a k)) (hT : IsPermRot D p j u ε T) : IsSimpAut (cpf cs χ) T := by
  have hr : ∀ a k, IsSimpAut (cpf (D.Q a).cs (D.Q a).chi) fun v => rowT (D.Q a).chi (j a k, u a k) (dact (ε a k) v) := fun a k =>
    TWN.autT (hε a k) (j a k) (u a k)
  have hTe : ∀ (a : D.A) (k : D.J a) (x : CPFVtx (D.Q a).B), x ∈ verts (cp D ⟨a, k⟩) →
      T (em D ⟨a, k⟩ x) = em D ⟨a, p a k⟩ (rowT (D.Q a).chi (j a k, u a k) (dact (ε a k) x)) := fun a k x hx => hT a k x hx
  refine ⟨⟨fun v hv => ?_, fun v hv v' hv' e => ?_, fun v hv => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨⟨a, k⟩, x, hx, rfl⟩ := (data D).2.1 v hv
    rw [hTe a k x hx]
    exact (data D).1 ⟨a, p a k⟩ _ ((hr a k).1.mapsTo hx)
  · obtain ⟨⟨a, k⟩, x, hx, rfl⟩ := (data D).2.1 v hv
    obtain ⟨⟨a', k'⟩, x', hx', rfl⟩ := (data D).2.1 v' hv'
    rw [hTe a k x hx, hTe a' k' x' hx'] at e
    have h := (data D).2.2.1 ⟨a, p a k⟩ _ ((hr a k).1.mapsTo hx) ⟨a', p a' k'⟩ _ ((hr a' k').1.mapsTo hx') e
    have h1 : (⟨a, p a k⟩ : Cmp D) = ⟨a', p a' k'⟩ := congrArg Sigma.fst h
    obtain rfl : a = a' := congrArg Sigma.fst h1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    obtain rfl := (p a).injective h1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    rw [(hr a k).1.injOn hx hx' h]
  · obtain ⟨⟨a, k⟩, y, hy, rfl⟩ := (data D).2.1 v hv
    obtain ⟨k, rfl⟩ := (p a).surjective k
    obtain ⟨x, hx, rfl⟩ := (hr a k).1.surjOn hy
    exact ⟨em D ⟨a, k⟩ x, (data D).1 ⟨a, k⟩ x hx, hTe a k x hx⟩
  · have h1 := (data D).2.2.2 (s.image T) (fun i : Cmp D => (pt D s ⟨i.1, (p i.1).symm i.2⟩).image fun v =>
      rowT (D.Q i.1).chi (j i.1 ((p i.1).symm i.2), u i.1 ((p i.1).symm i.2)) (dact (ε i.1 ((p i.1).symm i.2)) v)) ?_ ?_
    · rw [face_iff D hs, h1]
      constructor
      · rintro h ⟨a, k⟩
        exact ((hr a ((p a).symm k)).2 _ (Finset.filter_subset _ _)).1 (h ⟨a, (p a).symm k⟩)
      · rintro h ⟨a, k⟩
        have h2 := h ⟨a, p a k⟩
        change (pt D s ⟨a, (p a).symm (p a k)⟩).image (fun v => rowT (D.Q a).chi (j a ((p a).symm (p a k)), u a ((p a).symm (p a k)))
          (dact (ε a ((p a).symm (p a k))) v)) ∈ cp D ⟨a, p a k⟩ at h2
        rw [(p a).symm_apply_apply k] at h2
        exact ((hr a k).2 _ (Finset.filter_subset _ _)).2 h2
    · rintro ⟨a, k⟩ y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (hr a _).1.mapsTo ((mem_pt D).1 hx).1
    · intro v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨⟨a, k⟩, x, hx, rfl⟩ := (mem_of_pt D hs v).1 hv
        refine ⟨⟨a, p a k⟩, rowT (D.Q a).chi (j a k, u a k) (dact (ε a k) x), ?_, (hTe a k x ((mem_pt D).1 hx).1).symm⟩
        change _ ∈ (pt D s ⟨a, (p a).symm (p a k)⟩).image (fun v => rowT (D.Q a).chi (j a ((p a).symm (p a k)), u a ((p a).symm (p a k)))
          (dact (ε a ((p a).symm (p a k))) v))
        rw [(p a).symm_apply_apply k]
        exact Finset.mem_image_of_mem _ hx
      · rintro ⟨⟨a, k⟩, y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        refine ⟨_, ((mem_pt D).1 hx).2, ?_⟩
        rw [hTe _ _ _ ((mem_pt D).1 hx).1]
        change em D ⟨a, p a ((p a).symm k)⟩ _ = em D ⟨a, k⟩ _
        rw [(p a).apply_symm_apply k]

/-- the powers of a permuted map on one component -/
theorem permRot_pow (hε : ∀ a k, IsColDiag (D.Q a) (ε a k)) (hT : IsPermRot D p j u ε T) (a : D.A) (k : D.J a) (m : ℕ) :
    ∃ (Δ : Equiv.Perm (D.Q a).B) (z : (D.Q a).G), IsColDiag (D.Q a) Δ ∧ linU (D.Q a) Δ z = cycLin D p u ε a k m ∧
      ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi),
        T^[m] (D.emb a k v) = D.emb a ((p a ^ m) k) (rowT (D.Q a).chi (∑ i ∈ Finset.range m, j a ((p a ^ i) k), z) (dact Δ v)) := by
  induction m with
  | zero =>
    refine ⟨1, 1, ⟨fun _ _ => rfl, fun _ => rfl⟩, ?_, fun v hv => ?_⟩
    · refine LinearMap.ext fun y => ?_
      change F16.CoxeterSystem.geometricRepresentation (D.Q a).cs 1 (Finsupp.mapDomain id y) = y
      rw [Finsupp.mapDomain_id, F16.Glue.geometricRepresentation_one_apply]
    · rw [F52.Shared.dact_one]
      change D.emb a k v = D.emb a k (act (D.Q a).cs 1 v)
      rw [F52.Shared.act_one]
  | succ m ih =>
    obtain ⟨Δ, z, h1, h2, h3⟩ := ih
    obtain ⟨z', h4, h5⟩ := row_comp (D.Q a) (hε a ((p a ^ m) k)) h1 (j a ((p a ^ m) k)) (∑ i ∈ Finset.range m, j a ((p a ^ i) k)) (u a ((p a ^ m) k)) z
    refine ⟨ε a ((p a ^ m) k) * Δ, z', ⟨fun i i' => ?_, fun i => ?_⟩, ?_, fun v hv => ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (hε a _).1, h1.1]
    · rw [Equiv.Perm.mul_apply, (hε a _).2, h1.2]
    · rw [h4, h2]; rfl
    · rw [Function.iterate_succ_apply', h3 v hv, hT a _ _ ((TWN.autT h1 _ z).1.mapsTo hv), h5 v hv, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply]

theorem sigmaPerm_pow (p : ∀ a, Equiv.Perm (D.J a)) (c : Σ a, D.J a) (n : ℕ) :
    ((Equiv.sigmaCongrRight p : Equiv.Perm (Σ a, D.J a)) ^ n) c = ⟨c.1, (p c.1 ^ n) c.2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl

theorem sigmaPerm_period (p : ∀ a, Equiv.Perm (D.J a)) (c : Σ a, D.J a) :
    Function.minimalPeriod (Equiv.sigmaCongrRight p : Equiv.Perm (Σ a, D.J a)) c = Function.minimalPeriod (p c.1) c.2 := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, sigmaPerm_pow]
  obtain ⟨a, k⟩ := c
  simp

/-- the permuted map with its return maps -/
theorem permRot_cyc (hε : ∀ a k, IsColDiag (D.Q a) (ε a k)) (hT : IsPermRot D p j u ε T) (R : Finset (Σ a, D.J a))
    (hR : ∀ i, ∃! c, c ∈ R ∧ Equiv.Perm.SameCycle (Equiv.sigmaCongrRight p) c i) :
    ∃ (δ : ∀ c : Σ a, D.J a, Equiv.Perm (D.Q c.1).B) (k : (Σ a, D.J a) → ℕ) (w : ∀ c : Σ a, D.J a, (D.Q c.1).G),
      IsCycRot D T (Equiv.sigmaCongrRight p) R δ k w ∧ ∀ c, TWROT.mult (D.Q c.1) (δ c) (k c) (w c) = cycleS D p j u ε c := by
  have h := fun c : Σ a, D.J a => permRot_pow D hε hT c.1 c.2 (Function.minimalPeriod (p c.1) c.2)
  choose Δ z h1 h2 h3 using h
  refine ⟨Δ, fun c => ∑ m ∈ Finset.range (Function.minimalPeriod (p c.1) c.2), j c.1 ((p c.1 ^ m) c.2), z,
    ⟨permRot_aut D hε hT, fun i v hv => ⟨_, (TWN.autT (hε i.1 i.2) (j i.1 i.2) (u i.1 i.2)).1.mapsTo hv, hT i.1 i.2 v hv⟩, hR, fun c _ => h1 c, fun c _ v hv => ?_⟩,
    fun c => ?_⟩
  · rw [sigmaPerm_period, h3 c v hv, ← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]
  · unfold cycleS
    rw [← h2 c]
    rfl

end Expl

theorem explicit_proof : EXPLICIT := by
  intro B W _ _ M _ _ cs χ D p j u ε hε
  refine ⟨exists_permRot D p j u ε, fun T hT R hR => ?_⟩
  obtain ⟨δ, k, w, h, hm⟩ := permRot_cyc D hε hT R hR
  have h1 := ranks_proof B W M cs χ D T _ R δ k w h
  have h2 := (traces_proof B W M cs χ D T _ R δ k w h).2
  simp only [hm] at h1 h2
  exact ⟨h1, h2⟩

end REDRANKS

theorem REDRANKS.unitProof_REDRANKS : REDRANKS.UNIT_REDRANKS :=
  ⟨REDRANKS.ranks_proof, REDRANKS.traces_proof, REDRANKS.exchange_proof, REDRANKS.explicit_proof⟩
