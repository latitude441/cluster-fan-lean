# The statements of the geometry paper

*Convex polytopes and cluster stability spaces from doubled cluster fans*

This file belongs to `VERIFY.md`. It has one entry for each numbered statement, with the exact Lean statement of each theorem as Lean prints it. A theorem that has its statement in another entry has a link. Each theorem uses only axioms from `propext`, `Classical.choice` and `Quot.sound`. The conventions are in Section 1 of `VERIFY.md`; commit, toolchain, commands and limits are in Sections 4 to 6 there. To see one theorem in Lean, use the commands of part 8 of any entry of `VERIFY.md` with its name; the entry gives the file to import.

## Theorem A

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-a). Status: formal proof.

Note: Classification is the whole theorem, for all m >= 1; it also says that the fan exists and is unique. Classification_equivalences has the same result as three equivalences. The other theorems are for single cases: Proposition_9_20_b for m = 1, with the spectral radius of N; Theorem_11_35_a, Theorem_11_35_b and Theorem_11_35_c for m >= 2, n >= 3 and h > 4. Uniform_first_level (m = 1) and Uniform_higher_levels (m >= 2) are further theorems for n >= 3, with proofs that use no list of types; the case is given by m(n-2)(h-4) <= 2. In Uniform_first_level the set P is any set, so the polytopes are in Uniform_polytopes, and the statement on all convex functions is in Uniform_rigidity_first.

- `ClusterFan.Classification`: [entry 1.14](VERIFY.md#entry-1-14).

<a id="thm-clusterfan-classification-equivalences"></a>
**Lean theorem** `ClusterFan.Classification_equivalences` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Classification_equivalences (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W]
  [Finite W] (cs : CoxeterSystem M W) :
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
          FANONE.IsFan cs χ m Φ ∧
            ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANATYPEA.IsPolytope0 P ∧ FUSSNP.IsFaceFan (FUSSNP.rays χ m) Φ P) ↔
                FUSSCLASS.Listed M m) ∧
              ((∃ (S : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                    S.Finite ∧ FUSSNP.IsNormalFan (FUSSNP.rays χ m) Φ ((convexHull ℝ) S)) ↔
                  FUSSCLASS.Listed M m) ∧
                ((∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                    FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f →
                      ConvexOn ℝ Set.univ f →
                        ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f z = L z) ↔
                  ¬FUSSCLASS.Listed M m)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`FANATYPEA.IsPolytope0`](VERIFY-DEFINITIONS.md#def-fanatypea-ispolytope0), [`FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS.md#def-fussnp-isfacefan), [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays), [`FUSSCLASS.Listed`](VERIFY-DEFINITIONS.md#def-fussclass-listed), [`FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS.md#def-fussnp-isnormalfan), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan).

```text
'ClusterFan.Classification_equivalences' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fussclass.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Proposition_9_20_b`: [entry 1.15](VERIFY.md#entry-1-15).

<a id="thm-clusterfan-theorem-9-17-a"></a>
**Lean theorem** `ClusterFan.Theorem_9_17_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_17_a : FANRAD.UNIT_FANRAD

def FANRAD.UNIT_FANRAD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    3 ≤ Fintype.card B →
      10 < Nat.card { t : W // cs.IsReflection t } →
        ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            (∃! N : Matrix B B ℝ, FANRHO.IsFanMatrix cs χ ω N) ∧
              ∀ (N : Matrix B B ℝ),
                FANRHO.IsFanMatrix cs χ ω N →
                  2 < spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) ∧
                    ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                      F74.IsDecoration cs χ k →
                        (∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                            FANPOLY.LinearOnCones cs χ ω k f →
                              ConvexOn ℝ Set.univ f →
                                ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f z = L z) ∧
                          (¬∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                                FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ∧
                            (¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ∧
                              ¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_17_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `10 < Nat.card { t : W // cs.IsReflection t }`, `F74.IsFundamentalWeights M ω`.

The proof is in `Library/Steps/Fanrad.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-17-b"></a>
**Lean theorem** `ClusterFan.Theorem_9_17_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_17_b : FANTHM3.UNIT_FANTHM3

def FANTHM3.UNIT_FANTHM3 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    2 ≤ Fintype.card B →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsDecoration cs χ k →
              ∀ (N : Matrix B B ℝ),
                FANRHO.IsFanMatrix cs χ ω N →
                  FANROWCERT.O1 cs χ ω N ∧
                    (3 ≤ Fintype.card B →
                        (∃ (H : B → ℝ), FANROWCERT.IsHeight cs ω N H) →
                          Fintype.card B = 3 ∧ χ.order = 4 ∨
                            Fintype.card B = 4 ∧ χ.order = 5 ∨ Fintype.card B = 3 ∧ χ.order = 6) ∧
                      (spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2 → ∃ (H : B → ℝ), FANROWCERT.IsHeight cs ω N H) ∧
                        ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P) ↔
                            spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                          ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ↔
                              spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                            ((∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                                  FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ↔
                                spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                              ∀ (H : B → ℝ),
                                FANROWCERT.IsHeight cs ω N H →
                                  FANTIGHT.CondE χ H ∧
                                    FANTHM2.Mid cs χ ω k H ∧
                                      (∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                                          FANROWCERT.Below cs χ ω H L →
                                            ∀ (i j : B) (g g' : W) (n n' : ℤ),
                                              L
                                                    ((VIII93U.zL χ n)
                                                      (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) =
                                                  H i →
                                                L
                                                      ((VIII93U.zL χ n')
                                                        (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))) =
                                                    H j →
                                                  FANTIGHT.Common cs χ ω k
                                                    ((VIII93U.zL χ n)
                                                      (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i)))
                                                    ((VIII93U.zL χ n')
                                                      (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j)))) ∧
                                        FANTHM2.ConvexHeight cs χ ω k H
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANROWCERT.O1`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-o1), [`FANTIGHT.Common`](VERIFY-DEFINITIONS-2.md#def-fantight-common), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`FANTHM2.Mid`](VERIFY-DEFINITIONS-2.md#def-fanthm2-mid), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANTIGHT.CondE`](VERIFY-DEFINITIONS-2.md#def-fantight-conde), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANTHM2.ConvexHeight`](VERIFY-DEFINITIONS-2.md#def-fanthm2-convexheight), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_17_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ Fintype.card B`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANRHO.IsFanMatrix cs χ ω N`.

The proof is in `Library/Steps/Fanthm3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-17-c"></a>
**Lean theorem** `ClusterFan.Theorem_9_17_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_17_c : FANATYPEA.UNIT_FANATYPEA

def FANATYPEA.UNIT_FANATYPEA : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
      (χ : F16.Bicolouring cs) (ω : Fin n → Fin n →₀ ℝ),
      F74.IsFundamentalWeights (CoxeterMatrix.A n) ω →
        ∀ (k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (n ≤ 4 →
                ∃ (f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ),
                  FANPOLY.LinearOnCones cs χ ω k f ∧
                    FANPOLY.StrictlyConvex cs χ ω k f ∧
                      (∀ (m : ℤ) (w : W) (i : Fin n),
                          f (FANREAL.zpw χ m (FANZETA.wmul cs w ((1 / 2) • ω i, 0))) = FANATYPEA.hgt n (↑i + 1)) ∧
                        FANATYPEA.IsPolytope0 {z : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) | f z ≤ 1} ∧
                          FANPOLY.IsFaceFanOf cs χ ω k {z : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) | f z ≤ 1} ∧
                            ∃ (Q : Set ((Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ)),
                              Q.Finite ∧ FANPOLY.IsNormalFanOf cs χ ω k ((convexHull ℝ) Q)) ∧
              ((∃ (f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ),
                    FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ↔
                  n ≤ 4) ∧
                ((∃ (P : Set ((Fin n →₀ ℝ) × (Fin n →₀ ℝ))),
                      FANATYPEA.IsPolytope0 P ∧ FANPOLY.IsFaceFanOf cs χ ω k P) ↔
                    n ≤ 4) ∧
                  ((∃ (Q : Set ((Fin n →₀ ℝ) × (Fin n →₀ ℝ) →ₗ[ℝ] ℝ)),
                      Q.Finite ∧ FANPOLY.IsNormalFanOf cs χ ω k ((convexHull ℝ) Q)) ↔
                    n ≤ 4)
```

Definitions of the project: [`FANATYPEA.IsPolytope0`](VERIFY-DEFINITIONS.md#def-fanatypea-ispolytope0), [`FANZETA.wmul`](VERIFY-DEFINITIONS.md#def-fanzeta-wmul), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`FANATYPEA.hgt`](VERIFY-DEFINITIONS-2.md#def-fanatypea-hgt), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_17_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ n`, `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.A n) ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanatypea.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-17-d"></a>
**Lean theorem** `ClusterFan.Theorem_9_17_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_17_d : FANB3H.QPOLYTOPE

def FANB3H.QPOLYTOPE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (H : B → ℝ),
              FANPOLY.IsNormalFanOf cs χ ω k {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ | FANROWCERT.Below cs χ ω H L} →
                ∃ (S : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                  S.Finite ∧ {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ | FANROWCERT.Below cs χ ω H L} = (convexHull ℝ) S
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_17_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANPOLY.IsNormalFanOf cs χ ω k {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ | FANROWCERT.Below cs χ ω H L}`.

The proof is in `Library/Steps/Fanb3h.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-17-e"></a>
**Lean theorem** `ClusterFan.Theorem_9_17_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_17_e : FANTIGHT.UNIT_FANTIGHT

def FANTIGHT.UNIT_FANTIGHT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∀ (h : F74.XiVtx B → ℝ),
                (∀ (v : F74.XiVtx B), {v} ∈ F74.Xi cs χ ω k → 0 < h v) →
                  ∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                    FANPOLY.LinearOnCones cs χ ω k f ∧
                      (∀ (v : F74.XiVtx B), {v} ∈ F74.Xi cs χ ω k → f (F74.xiRay χ k v) = h v) ∧
                        (∀ (f' : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                            FANPOLY.LinearOnCones cs χ ω k f' →
                              (∀ (v : F74.XiVtx B), {v} ∈ F74.Xi cs χ ω k → f' (F74.xiRay χ k v) = h v) → f' = f) ∧
                          (FANPOLY.StrictlyConvex cs χ ω k f ↔ FANTIGHT.PairCond cs χ ω k h) ∧
                            (FANTIGHT.PairCond cs χ ω k h →
                              FANPOLY.IsNormalFanOf cs χ ω k
                                {L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ |
                                  ∀ (v : F74.XiVtx B), {v} ∈ F74.Xi cs χ ω k → L (F74.xiRay χ k v) ≤ h v})) ∧
              (∀ (Φ : Finset (Finset (F74.XiVtx B))),
                  (∀ c ∈ Φ, FANTIGHT.Flagged cs χ ω k c) →
                    (∀ c ∈ Φ, Submodule.span ℝ (F74.xiRay χ k '' ↑c) = ⊤) →
                      (∀ c ∈ Φ,
                          ∀ c' ∈ Φ,
                            F74.coneOf (F74.xiRay χ k) c ∩ F74.coneOf (F74.xiRay χ k) c' =
                              F74.coneOf (F74.xiRay χ k) (c ∩ c')) →
                        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), ∃ c ∈ Φ, z ∈ F74.coneOf (F74.xiRay χ k) c) →
                          Φ = F1.facets (F74.Xi cs χ ω k)) ∧
                (∀ (N : Matrix B B ℝ),
                    FANRHO.IsFanMatrix cs χ ω N →
                      ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P) ∨
                          (∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ∨
                            ∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                              FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) →
                        spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                  ((∀ (v : F74.XiVtx B),
                        {v} ∈ F74.Xi cs χ ω k →
                          ∃ (n : ℤ) (g : W) (i : B),
                            2 • F74.xiRay χ k v =
                              (VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) ∧
                      ∀ (n : ℤ) (g : W) (i : B),
                        ∃ (v : F74.XiVtx B),
                          {v} ∈ F74.Xi cs χ ω k ∧
                            2 • F74.xiRay χ k v =
                              (VIII93U.zL χ n) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) ∧
                    (∃ (h : B → ℝ),
                        (∀ (i : B), 0 < h i) ∧
                          (∀ (i i' : B) (g : W),
                              ω i' = -((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i) → h i' = h i) ∧
                            FANTIGHT.CondE χ h) ∧
                      ∀ (h : B → ℝ),
                        (∀ (i : B), 0 < h i) →
                          (∀ (i i' : B) (g : W),
                              ω i' = -((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i) → h i' = h i) →
                            ∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                              FANTIGHT.HBound cs χ ω h L →
                                ∀ (i j : B) (g g' : W) (a : ℤ),
                                  ∀ d ≤ χ.order + 2,
                                    L ((VIII93U.zL χ a) (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) =
                                        h i →
                                      L
                                            ((VIII93U.zL χ (a + ↑d))
                                              (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))) =
                                          h j →
                                        (i = j →
                                            ((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i) =
                                                ((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j) →
                                              d < 2) ∧
                                          (FANTIGHT.CondE χ h →
                                              ∀ (p q : ℕ),
                                                p + q = d →
                                                  2 * p ≤ χ.order + 2 →
                                                    2 * q ≤ χ.order + 2 →
                                                      ∀ (m : B → ℝ),
                                                        FANTIGHT.IsExcess cs ω
                                                            (((F16.CoxeterSystem.geometricRepresentation cs) g)
                                                                (ω i) +
                                                              ((F16.CoxeterSystem.geometricRepresentation cs) g')
                                                                (ω j))
                                                            i j m →
                                                          m ≠ 0 →
                                                            ¬∀ (l : B),
                                                                FANTIGHT.Sg M p i l + FANTIGHT.Sg M q j l ≤ m l) ∧
                                            (FANTIGHT.CondE χ h →
                                              ((d ≤ 1 ∨ χ.order + 1 ≤ d) ∨
                                                  (d = 2 ∨ d = χ.order) ∧
                                                    ∃ (N : Matrix B B ℝ),
                                                      FANRHO.IsFanMatrix cs χ ω N ∧
                                                        ∀ (i : B), N.mulVec h i < 2 * h i) →
                                                FANTIGHT.Common cs χ ω k
                                                  ((VIII93U.zL χ a)
                                                    (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i)))
                                                  ((VIII93U.zL χ (a + ↑d))
                                                    (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))))
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANTIGHT.HBound`](VERIFY-DEFINITIONS-2.md#def-fantight-hbound), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANTIGHT.Flagged`](VERIFY-DEFINITIONS-2.md#def-fantight-flagged), [`FANTIGHT.IsExcess`](VERIFY-DEFINITIONS-2.md#def-fantight-isexcess), [`FANTIGHT.Common`](VERIFY-DEFINITIONS-2.md#def-fantight-common), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`FANTIGHT.Sg`](VERIFY-DEFINITIONS-2.md#def-fantight-sg), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANTIGHT.CondE`](VERIFY-DEFINITIONS-2.md#def-fantight-conde), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FANTIGHT.PairCond`](VERIFY-DEFINITIONS-2.md#def-fantight-paircond), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_17_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fantight.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-17-f"></a>
**Lean theorem** `ClusterFan.Theorem_9_17_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_17_f : FANTHM2.UNIT_FANTHM2

def FANTHM2.UNIT_FANTHM2 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (N : Matrix B B ℝ),
              FANRHO.IsFanMatrix cs χ ω N →
                (∀ (H : B → ℝ) (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                    FANROWCERT.Below cs χ ω H L →
                      ∀ (i j : B) (g g' : W) (n : ℤ) (p q : ℕ),
                        p ≤ χ.order + 2 →
                          q ≤ χ.order + 2 →
                            ∀ (a a' : ℝ),
                              0 ≤ a →
                                0 ≤ a' →
                                  ∀ (s : Finset ℕ) (c : ℕ → ℝ) (u : ℕ → W) (e : ℕ → B),
                                    (∀ x ∈ s, 0 ≤ c x) →
                                      a • ((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i) +
                                            a' • ((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j) =
                                          ∑ x ∈ s,
                                            c x • ((F16.CoxeterSystem.geometricRepresentation cs) (u x)) (ω (e x)) →
                                        L
                                              ((VIII93U.zL χ n)
                                                (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) =
                                            H i →
                                          L
                                                ((VIII93U.zL χ (n + ↑p + ↑q))
                                                  (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))) =
                                              H j →
                                            a *
                                                  (Real.cos ((↑p + 1 / 2) * VIII93U.ang χ) /
                                                      Real.cos (VIII93U.ang χ / 2) *
                                                    H i) +
                                                a' *
                                                  (Real.cos ((↑q + 1 / 2) * VIII93U.ang χ) /
                                                      Real.cos (VIII93U.ang χ / 2) *
                                                    H j) ≤
                                              ∑ x ∈ s, c x * H (e x)) ∧
                  (∀ (H : B → ℝ),
                      FANROWCERT.IsHeight cs ω N H →
                        FANTIGHT.CondE χ H → FANTHM2.Mid cs χ ω k H → FANTHM2.ConvexHeight cs χ ω k H) ∧
                    (Fintype.card B = 2 →
                        FANROWCERT.O1 cs χ ω N ∧
                          (∀ (x b : ℕ × B) (δ : ℕ),
                              FANPOLY.bit χ x.2 = x.1 % 2 →
                                FANPOLY.bit χ b.2 = b.1 % 2 →
                                  b.1 = x.1 + δ →
                                    2 ≤ δ →
                                      δ + 1 ≤ χ.order →
                                        FANROWCERT.Excluded cs χ ω N (FANROWCERT.ray cs χ ω x 0)
                                          (FANROWCERT.ray cs χ ω b 0)) ∧
                            ∀ (H : B → ℝ),
                              FANROWCERT.IsHeight cs ω N H →
                                FANTIGHT.CondE χ H ∧
                                  FANTHM2.Mid cs χ ω k H ∧
                                    (∀ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                                        FANROWCERT.Below cs χ ω H L →
                                          ∀ (i j : B) (g g' : W) (n n' : ℤ),
                                            L
                                                  ((VIII93U.zL χ n)
                                                    (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i))) =
                                                H i →
                                              L
                                                    ((VIII93U.zL χ n')
                                                      (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j))) =
                                                  H j →
                                                FANTIGHT.Common cs χ ω k
                                                  ((VIII93U.zL χ n)
                                                    (((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i)))
                                                  ((VIII93U.zL χ n')
                                                    (((F16.CoxeterSystem.geometricRepresentation cs) g') (ω j)))) ∧
                                      FANTHM2.ConvexHeight cs χ ω k H) ∧
                      (Fintype.card B = 2 →
                        (FANROWCERT.IsHeight cs ω N fun (x : B) ↦ 1) ∧ FANTHM2.ConvexHeight cs χ ω k fun (x : B) ↦ 1)
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`VIII93U.zL`](VERIFY-DEFINITIONS-3.md#def-viii93u-zl), [`FANROWCERT.ray`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-ray), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANROWCERT.Excluded`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-excluded), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANROWCERT.Below`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-below), [`FANROWCERT.O1`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-o1), [`FANTIGHT.Common`](VERIFY-DEFINITIONS-2.md#def-fantight-common), [`FANPOLY.bit`](VERIFY-DEFINITIONS.md#def-fanpoly-bit), [`FANTHM2.Mid`](VERIFY-DEFINITIONS-2.md#def-fanthm2-mid), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANTIGHT.CondE`](VERIFY-DEFINITIONS-2.md#def-fantight-conde), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANTHM2.ConvexHeight`](VERIFY-DEFINITIONS-2.md#def-fanthm2-convexheight), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`VIII93U.ang`](VERIFY-DEFINITIONS-3.md#def-viii93u-ang).

```text
'ClusterFan.Theorem_9_17_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANRHO.IsFanMatrix cs χ ω N`.

The proof is in `Library/Steps/Fanthm2.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-18-a"></a>
**Lean theorem** `ClusterFan.Theorem_9_18_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_18_a : FANATYPEA.UNIT_FANATYPEA
```

This is the same proposition as in `ClusterFan.Theorem_9_17_c`: [statement](#thm-clusterfan-theorem-9-17-c).

```text
'ClusterFan.Theorem_9_18_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ n`, `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.A n) ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanatypea.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-18-b"></a>
**Lean theorem** `ClusterFan.Theorem_9_18_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_18_b : FANTIGHT.UNIT_FANTIGHT
```

This is the same proposition as in `ClusterFan.Theorem_9_17_e`: [statement](#thm-clusterfan-theorem-9-17-e).

```text
'ClusterFan.Theorem_9_18_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fantight.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-18-c"></a>
**Lean theorem** `ClusterFan.Theorem_9_18_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_18_c : FANB3H.TYPEB3

def FANB3H.TYPEB3 : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (χ : F16.Bicolouring cs)
  (ω : Fin 3 → Fin 3 →₀ ℝ),
  F74.IsFundamentalWeights (CoxeterMatrix.B 3) ω →
    χ.order = 6 ∧
      (∀ (N : Matrix (Fin 3) (Fin 3) ℝ),
          FANRHO.IsFanMatrix cs χ ω N →
            FANROWCERT.IsHeight cs ω N ![35, 59, 34 * √2] ∧ spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
        ∀ (k : (Fin 3 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k → FANB3H.PolytopalBy cs χ ω k ![35, 59, 34 * √2]
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANB3H.PolytopalBy`](VERIFY-DEFINITIONS-2.md#def-fanb3h-polytopalby), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_18_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.B 3) ω`.

The proof is in `Library/Steps/Fanb3h.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-18-d"></a>
**Lean theorem** `ClusterFan.Theorem_9_18_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_18_d : FANB3H.DIAGRAMB3

def FANB3H.DIAGRAMB3 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (a b c : B),
  FANTHM3.IsB3 M a b c →
    F16.IsIrreducible M ∧
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (H : B → ℝ),
            H a = 35 →
              H b = 59 →
                H c = 34 * √2 →
                  χ.order = 6 ∧
                    (∀ (N : Matrix B B ℝ),
                        FANRHO.IsFanMatrix cs χ ω N →
                          FANROWCERT.IsHeight cs ω N H ∧ spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                      ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                        F74.IsDecoration cs χ k → FANB3H.PolytopalBy cs χ ω k H
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANTHM3.IsB3`](VERIFY-DEFINITIONS-2.md#def-fanthm3-isb3), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANB3H.PolytopalBy`](VERIFY-DEFINITIONS-2.md#def-fanb3h-polytopalby), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_18_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `FANTHM3.IsB3 M a b c`.

The proof is in `Library/Steps/Fanb3h.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Theorem_11_35_a`: [entry 1.16](VERIFY.md#entry-1-16).

- `ClusterFan.Theorem_11_35_b`: [entry 1.17](VERIFY.md#entry-1-17).

- `ClusterFan.Theorem_11_35_c`: [entry 1.18](VERIFY.md#entry-1-18).

<a id="thm-clusterfan-uniform-first-level"></a>
**Lean theorem** `ClusterFan.Uniform_first_level` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

For `m = 1` and `n ≥ 3`: each of the three properties holds if and only if `(n - 2)(h - 4) ≤ 2`. Here `P` is some set. So this theorem does not say that a polytope exists; `Uniform_polytopes` does. It does not say that each convex function that is linear on the cones is linear; `Uniform_rigidity_first` does. `Theorem_B_a` says that the weights and the decoration in the hypotheses exist. The weights are twice the printed `ω_i`; this does not change the fan or the matrix `N`.

```lean
theorem ClusterFan.Uniform_first_level (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hc : 3 ≤ Fintype.card B) (χ : F16.Bicolouring cs)
  (ω : B → B →₀ ℝ) (hω : F74.IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
  (hk : F74.IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : FANRHO.IsFanMatrix cs χ ω N) :
  ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ↔
      1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P) ↔
        1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
      ((∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ), FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ↔
        1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex).

```text
'ClusterFan.Uniform_first_level' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANRHO.IsFanMatrix cs χ ω N`.

The proof is in `Library/Uniform/AllLevels.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-uniform-higher-levels"></a>
**Lean theorem** `ClusterFan.Uniform_higher_levels` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

For `m ≥ 2` and `n ≥ 3`. `Polytopal` has the strictly convex function and the two polytopes. `NotPolytopal` has the statement on all convex functions, and it excludes all sets and not only polytopes. The case is given by `m(n - 2)(h - 4) ≤ 2` and not by the type `A_3`; `Small_diagrams` has the types.

```lean
theorem ClusterFan.Uniform_higher_levels (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hc : 3 ≤ Fintype.card B) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 2 ≤ m) :
  (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), UniformBC.FANONE.IsFan cs χ m Φ) ∧
    ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
      UniformBC.FANONE.IsFan cs χ m Φ →
        (UniformBC.Geometry.Polytopal (UniformBC.FUSSNP.rays χ m) Φ ↔ m * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
          (UniformBC.FUSSNP.NotPolytopal (UniformBC.FUSSNP.rays χ m) Φ ↔ 2 < m * (Fintype.card B - 2) * (χ.order - 4))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`UniformBC.FANONE.IsFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fanone-isfan), [`UniformBC.Geometry.Polytopal`](VERIFY-DEFINITIONS-6.md#def-uniformbc-geometry-polytopal), [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`UniformBC.FUSSNP.rays`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-rays), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`UniformBC.FUSSNP.NotPolytopal`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-notpolytopal).

```text
'ClusterFan.Uniform_higher_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `2 ≤ m`.

The proof is in `Library/Uniform/AllLevels.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem B

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b). Status: formal proof.

Note: see Theorem 8.2 of this paper.

- `ClusterFan.Theorem_10_5`: [entry 1.19](VERIFY.md#entry-1-19).

## Theorem C

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-c). Status: formal proof.

Note: see Theorem 8.7 of this paper.

- `ClusterFan.Theorem_10_9_a`: [entry 1.20](VERIFY.md#entry-1-20).

- `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

- `ClusterFan.Theorem_10_9_c`: [entry 1.22](VERIFY.md#entry-1-22).

- `ClusterFan.Theorem_10_9_d`: [entry 1.23](VERIFY.md#entry-1-23).

- `ClusterFan.Theorem_10_9_e`: [entry 1.24](VERIFY.md#entry-1-24).

## Lemma 2.1 (Lemma 2.1 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-1). Status: formal proof.

- `ClusterFan.Lemma_2_1`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-2-1).

## Definition 2.2 (Definition 2.2 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-2). Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

## Definition 2.3 (Definition 2.3 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-3). Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

## Lemma 2.4 (Lemma 2.6 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-4). Status: formal proof.

Note: m = 1: Lemma_2_6; m >= 2: the last part of Lemma_11_3 (clause S113).

- `ClusterFan.Lemma_2_6`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-2-6).

- `ClusterFan.Lemma_11_3`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-11-3).

## Lemma 2.5 (Lemma 2.4 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-5). Status: formal proof.

- `ClusterFan.Lemma_2_4`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-2-4).

## Theorem 2.6 (the cluster fan; Theorem 2.5 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-6). Status: formal proof.

- `ClusterFan.Theorem_2_5`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-2-5).

## Lemma 2.7 (Lemma 2.7 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-7). Status: formal proof.

Note: m >= 2: Lemma_11_3; m = 1: Lemma_2_4 and Theorem_2_5, and clause LIFTS of Cut_spaces_m for the two readings of a cluster.

- `ClusterFan.Lemma_11_3`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-11-3).

- `ClusterFan.Lemma_2_4`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-2-4).

- `ClusterFan.Theorem_2_5`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-2-5).

- `ClusterFan.Cut_spaces_m`: [statement](VERIFY-FAN.md#thm-clusterfan-cut-spaces-m).

## Lemma 2.8 (Lemma 5.1 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-8). Status: formal proof.

Note: m = 1: Lemma_5_1_a and Lemma_5_1_b; m >= 2: Lemma_11_4.

- `ClusterFan.Lemma_5_1_a`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-1-a).

- `ClusterFan.Lemma_5_1_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-1-b).

- `ClusterFan.Lemma_11_4`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-11-4).

## Definition 2.9 (Definition 5.4 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-9). Status: definition, nothing to prove.

- `ClusterFan.Definition_11_5_a`: [statement](VERIFY-FAN.md#thm-clusterfan-definition-11-5-a).

- `ClusterFan.Definition_11_5_b`: [statement](VERIFY-FAN.md#thm-clusterfan-definition-11-5-b).

- `ClusterFan.Definition_11_5_c`: [statement](VERIFY-FAN.md#thm-clusterfan-definition-11-5-c).

## Lemma 2.10 (Lemma 5.2 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-10). Status: formal proof.

Note: the Lean statement compares the condition without places with the condition with places.

- `ClusterFan.Lemma_5_2`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-2).

## Definition 2.11 (Definition 5.5 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-11). Status: definition, nothing to prove.

Note: a definition. Definition_11_18 has the fan of the linked pairs for m >= 2. For m = 1 the cones of the linked pairs of facets are in Linked_pairs, and Theorem_B_c compares the linked pairs with the relation that the Lean fan uses.

- `ClusterFan.Definition_11_18`: [statement](VERIFY-FAN.md#thm-clusterfan-definition-11-18).

## Lemma 2.12 (Lemma 5.14 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-12). Status: formal proof.

Note: m = 1: part (1) is Lemma_5_8_a, Lemma_5_8_b and Lemma_5_8_c; part (2) is in Theorem_B_d; parts (3) and (4) are Linked_pairs. m >= 2: all four parts are Lemma_11_19.

- `ClusterFan.Theorem_B_d`: [entry 1.10](VERIFY.md#entry-1-10).

- `ClusterFan.Linked_pairs`: [statement](VERIFY-FAN.md#thm-clusterfan-linked-pairs).

- `ClusterFan.Lemma_5_8_a`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-8-a).

- `ClusterFan.Lemma_5_8_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-8-b).

- `ClusterFan.Lemma_5_8_c`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-8-c).

- `ClusterFan.Lemma_11_19`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-11-19).

## Theorem 2.13 (Theorem B of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-13). Status: formal proof.

- `ClusterFan.Theorem_B_a`: [entry 1.7](VERIFY.md#entry-1-7).

- `ClusterFan.Theorem_B_b`: [entry 1.8](VERIFY.md#entry-1-8).

- `ClusterFan.Theorem_B_c`: [entry 1.9](VERIFY.md#entry-1-9).

- `ClusterFan.Theorem_B_d`: [entry 1.10](VERIFY.md#entry-1-10).

## Theorem 2.14 (Theorem 6.1 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-14). Status: formal proof.

- `ClusterFan.Theorem_11_1`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-11-1).

## Corollary 2.15 (Corollary 5.13 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-15). Status: formal proof.

- `ClusterFan.Lemma_5_7`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-5-7).

- `ClusterFan.Star_one`: [statement](VERIFY-FAN.md#thm-clusterfan-star-one).

## Theorem 2.16 (sign law; Theorem 4.11 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-16). Status: formal proof.

Note: m = 1 and the two sharp cases: Theorem_4_17; m >= 2: Phase_law_m.

- `ClusterFan.Theorem_4_17`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-4-17).

- `ClusterFan.Phase_law_m`: [statement](VERIFY-FAN.md#thm-clusterfan-phase-law-m).

- `ClusterFan.Theorem_11_16`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-11-16).

## Corollary 2.17 (Corollary 3.12 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-17). Status: formal proof.

- `ClusterFan.Corollary_3_11_a`: [statement](VERIFY-FAN.md#thm-clusterfan-corollary-3-11-a).

- `ClusterFan.Corollary_3_11_b`: [statement](VERIFY-FAN.md#thm-clusterfan-corollary-3-11-b).

## Lemma 2.18 (exchange relation; Lemma 2.8 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-18). Status: formal proof.

Note: all m >= 1.

- `ClusterFan.Exchange_lemma`: [statement](VERIFY-FAN.md#thm-clusterfan-exchange-lemma).

## Lemma 2.19 (Lemma 3.14 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-19). Status: formal proof.

Note: the coefficient -1 and the signs m_e >= 0 are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d and in Exchange_lemma.

- `ClusterFan.Lemma_3_12_a`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-12-a).

- `ClusterFan.Lemma_3_12_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-12-b).

- `ClusterFan.Lemma_10_1_a`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-a).

- `ClusterFan.Lemma_10_1_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-b).

- `ClusterFan.Lemma_10_1_c`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-c).

- `ClusterFan.Lemma_10_1_d`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-d).

- `ClusterFan.Exchange_lemma`: [statement](VERIFY-FAN.md#thm-clusterfan-exchange-lemma).

## Proposition 2.20 (Proposition 3.15 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-20). Status: formal proof.

Note: the coefficient -1 and the signs are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d.

- `ClusterFan.Proposition_3_13`: [statement](VERIFY-FAN.md#thm-clusterfan-proposition-3-13).

- `ClusterFan.Lemma_10_1_a`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-a).

- `ClusterFan.Lemma_10_1_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-b).

- `ClusterFan.Lemma_10_1_c`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-c).

- `ClusterFan.Lemma_10_1_d`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-d).

## Lemma 2.21 (Lemma 4.9 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-21). Status: formal proof.

- `ClusterFan.Lemma_4_10`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-4-10).

## Lemma 2.22 (Lemma 3.1 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-22). Status: formal proof.

- `ClusterFan.Lemma_3_1`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-1).

## Proposition 2.23 (truncation; Proposition 3.4 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-23). Status: formal proof.

- `ClusterFan.Proposition_3_4`: [statement](VERIFY-FAN.md#thm-clusterfan-proposition-3-4).

## Theorem 2.24 (Theorem 3.6 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-24). Status: formal proof.

- `ClusterFan.Theorem_3_6_a`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-3-6-a).

- `ClusterFan.Theorem_3_6_b`: [statement](VERIFY-FAN.md#thm-clusterfan-theorem-3-6-b).

## Lemma 2.25 (Lemma 3.8 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-25). Status: formal proof.

- `ClusterFan.Lemma_3_8`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-8).

## Proposition 2.26 (Proposition 5.7 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-26). Status: formal proof.

- `ClusterFan.Proposition_5_3`: [statement](VERIFY-FAN.md#thm-clusterfan-proposition-5-3).

## Lemma 2.27 (Lemma 5.6 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-27). Status: formal proof.

- `ClusterFan.Lemma_11_6`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-11-6).

## Proposition 2.28 (Proposition 5.9 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-28). Status: formal proof.

- `ClusterFan.Proposition_5_5`: [statement](VERIFY-FAN.md#thm-clusterfan-proposition-5-5).

## Example 2.29 (rank one; Example 13.1 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-29). Status: formal proof.

- `ClusterFan.Example_8_1_a`: [statement](VERIFY-FAN.md#thm-clusterfan-example-8-1-a).

- `ClusterFan.Example_8_1_b`: [statement](VERIFY-FAN.md#thm-clusterfan-example-8-1-b).

- `ClusterFan.Example_8_1_c`: [statement](VERIFY-FAN.md#thm-clusterfan-example-8-1-c).

## Lemma 2.30

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-30). Status: formal proof.

Note: all three parts: Negative_simple_link, which takes the irreducible components of W_J as data; Negative_simple_link_data says that these data exist. The formal proof of Theorem 7.2 (Theorem_8_6) does not use this lemma.

<a id="thm-clusterfan-negative-simple-link"></a>
**Lean theorem** `ClusterFan.Negative_simple_link` (import `ClusterFan.Statements`). New in `cluster-fan-v1.2`.

The irreducible components of `W_J` are data (`IsComps`); `Negative_simple_link_data` says that they exist, with their weights and the projection `p`.

```lean
theorem ClusterFan.Negative_simple_link {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hM : F16.IsIrreducible M) (ω : B → B →₀ ℝ)
  (hω : F74.IsFundamentalWeights M ω) (i : B) (r : ℕ) (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B)
  (hcomp : FANLINKD.IsComps χ i Q e) (ω' : (j : Fin r) → (Q j).B → (Q j).B →₀ ℝ)
  (hω' : ∀ (j : Fin r), F74.IsFundamentalWeights (Q j).M (ω' j)) (p : (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ)
  (hp : FANGAP.IsProjJ M i p) :
  { root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) } ∈ F16.verts (F16.cpf cs χ) ∧
    {D : Set (B →₀ ℝ) |
          ∃ (C : Finset (B →₀ ℝ)), F74.IsCluster χ C ∧ -F16.simpleRoot i ∈ C ∧ D = ↑C \ {-F16.simpleRoot i}} =
        {D : Set (B →₀ ℝ) |
          ∃ (F : (j : Fin r) → Finset ((Q j).B →₀ ℝ)),
            (∀ (j : Fin r), F74.IsCluster (Q j).chi (F j)) ∧ D = ⋃ (j : Fin r), Finsupp.mapDomain (e j) '' ↑(F j)} ∧
      ((∀ u ∈ F16.parabolic cs {k : B | k ≠ i},
            ∀ (v : B →₀ ℝ),
              p (((F16.CoxeterSystem.geometricRepresentation cs) u) v) =
                ((F16.CoxeterSystem.geometricRepresentation cs) u) (p v)) ∧
          p ((FANJOIN.lamb χ ω) (-F16.simpleRoot i)) = 0 ∧
            ∀ (j : Fin r),
              ∀ b ∈ F16.aPos (Q j).cs,
                p ((FANJOIN.lamb χ ω) (Finsupp.mapDomain (e j) b)) =
                  Finsupp.mapDomain (e j) ((FANJOIN.lamb (Q j).chi (ω' j)) b)) ∧
        (∀ (v : F16.CPFVtx B),
            v ∈
                F16.verts
                  (F1.link (F16.cpf cs χ)
                    {{ root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) }}) ↔
              ∃ (b : B →₀ ℝ),
                FANGAP.AlmostPosJ Q e b ∧
                  ∃ g ∈ F16.parabolic cs {k : B | k ≠ i},
                    v =
                      { root := b,
                        pt := ((F16.CoxeterSystem.geometricRepresentation cs) g) ((FANJOIN.lamb χ ω) b) }) ∧
          ∃ (Ψ : F16.CPFVtx B → F16.CPFVtx B),
            (∀ (b : B →₀ ℝ),
                FANGAP.AlmostPosJ Q e b →
                  ∀ g ∈ F16.parabolic cs {k : B | k ≠ i},
                    Ψ { root := b, pt := ((F16.CoxeterSystem.geometricRepresentation cs) g) ((FANJOIN.lamb χ ω) b) } =
                      { root := b,
                        pt := ((F16.CoxeterSystem.geometricRepresentation cs) g) (p ((FANJOIN.lamb χ ω) b)) }) ∧
              Set.BijOn Ψ
                  ↑(F16.verts
                      (F1.link (F16.cpf cs χ)
                        {{ root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) }}))
                  ↑(F16.verts (FANGAP.cpfJ Q e)) ∧
                (∀
                    t ⊆
                      F16.verts
                        (F1.link (F16.cpf cs χ)
                          {{ root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) }}),
                    t ∈
                        F1.link (F16.cpf cs χ)
                          {{ root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) }} ↔
                      Finset.image Ψ t ∈ FANGAP.cpfJ Q e) ∧
                  ∀ g ∈ F16.parabolic cs {k : B | k ≠ i},
                    ∀
                      v ∈
                        F16.verts
                          (F1.link (F16.cpf cs χ)
                            {{ root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) }}),
                      F16.act cs g v ∈
                          F16.verts
                            (F1.link (F16.cpf cs χ)
                              {{ root := -F16.simpleRoot i, pt := (FANJOIN.lamb χ ω) (-F16.simpleRoot i) }}) ∧
                        Ψ (F16.act cs g v) = F16.act cs g (Ψ v)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANLINKD.IsComps`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-iscomps), [`FANGAP.IsProjJ`](VERIFY-DEFINITIONS-5.md#def-fangap-isprojj), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANJOIN.lamb`](VERIFY-DEFINITIONS-2.md#def-fanjoin-lamb), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster), [`F16.parabolic`](VERIFY-DEFINITIONS-2.md#def-f16-parabolic), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`FANGAP.AlmostPosJ`](VERIFY-DEFINITIONS-5.md#def-fangap-almostposj), [`FANGAP.cpfJ`](VERIFY-DEFINITIONS-5.md#def-fangap-cpfj), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act).

```text
'ClusterFan.Negative_simple_link' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANLINKD.IsComps χ i Q e`, `∀ (j : Fin r), F74.IsFundamentalWeights (Q j).M (ω' j)`, `FANGAP.IsProjJ M i p`.

The proof is in `Library/Steps/Geoneglink.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-negative-simple-link-data"></a>
**Lean theorem** `ClusterFan.Negative_simple_link_data` (import `ClusterFan.Statements`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Negative_simple_link_data {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hM : F16.IsIrreducible M) (i : B) :
  (∃ (ω : B → B →₀ ℝ), F74.IsFundamentalWeights M ω) ∧
    (∃ (p : (B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ), FANGAP.IsProjJ M i p) ∧
      ∃ (r : ℕ) (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B),
        FANLINKD.IsComps χ i Q e ∧
          ∃ (ω' : (j : Fin r) → (Q j).B → (Q j).B →₀ ℝ), ∀ (j : Fin r), F74.IsFundamentalWeights (Q j).M (ω' j)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANGAP.IsProjJ`](VERIFY-DEFINITIONS-5.md#def-fangap-isprojj), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANLINKD.IsComps`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-iscomps).

```text
'ClusterFan.Negative_simple_link_data' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Geoneglink.lean`, with a hand proof and a fidelity statement in the comments.



## Lemma 2.31 (Lemma 7.1 of the fan paper)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-2-31). Status: formal proof.

- `ClusterFan.Lemma_6_1`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-6-1).

## Lemma 3.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-3-1). Status: formal proof.

- `ClusterFan.Lemma_10_1_a`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-a).

- `ClusterFan.Lemma_10_1_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-b).

- `ClusterFan.Lemma_10_1_c`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-c).

- `ClusterFan.Lemma_10_1_d`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-d).

## Proposition 3.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-3-2). Status: formal proof.

<a id="thm-clusterfan-proposition-10-2"></a>
**Lean theorem** `ClusterFan.Proposition_10_2` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_10_2 : VIII10A.UNIT_VIII10A
```

This is the same proposition as in `ClusterFan.Lemma_10_1_b`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-b).

```text
'ClusterFan.Proposition_10_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Viii10a.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-3-3). Status: formal proof.

<a id="thm-clusterfan-lemma-10-3"></a>
**Lean theorem** `ClusterFan.Lemma_10_3` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_3 : VIII10B.UNIT_VIII10B
```

This is the same proposition as in `ClusterFan.Lemma_10_1_c`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-c).

```text
'ClusterFan.Lemma_10_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Viii10b.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 4.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-1). Status: formal proof.

Note: m = 1: Theorem_9_7_a and Theorem_9_7_b; m >= 2: Theorem_11_35_a, Theorem_11_35_b and Theorem_11_35_c. Uniform_rigidity_first (m = 1) and Uniform_rigidity_higher (m >= 2) are further theorems, with proofs that use no list of types; they also say that the spectral radius of N is greater than 2.

- `ClusterFan.Theorem_11_35_a`: [entry 1.16](VERIFY.md#entry-1-16).

- `ClusterFan.Theorem_11_35_b`: [entry 1.17](VERIFY.md#entry-1-17).

- `ClusterFan.Theorem_11_35_c`: [entry 1.18](VERIFY.md#entry-1-18).

<a id="thm-clusterfan-theorem-9-7-a"></a>
**Lean theorem** `ClusterFan.Theorem_9_7_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_7_a : FANRAD.UNIT_FANRAD
```

This is the same proposition as in `ClusterFan.Theorem_9_17_a`: [statement](#thm-clusterfan-theorem-9-17-a).

```text
'ClusterFan.Theorem_9_7_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `10 < Nat.card { t : W // cs.IsReflection t }`, `F74.IsFundamentalWeights M ω`.

The proof is in `Library/Steps/Fanrad.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-7-b"></a>
**Lean theorem** `ClusterFan.Theorem_9_7_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_7_b : FANCOR.CRITERION

def FANCOR.CRITERION : Prop :=
∀ (B : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B),
  F16.IsIrreducible M →
    3 ≤ Fintype.card B →
      (∀ (W : Type) [inst : Group W] [Finite W] (cs : CoxeterSystem M W),
          10 < Nat.card { t : W // cs.IsReflection t }) →
        VIII93U.RigidFan M
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII93U.RigidFan`](VERIFY-DEFINITIONS-3.md#def-viii93u-rigidfan).

```text
'ClusterFan.Theorem_9_7_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `∀ (W : Type) [inst : Group W] [Finite W] (cs : CoxeterSystem M W), 10 < Nat.card { t : W // cs.IsReflection t }`.

The proof is in `Library/Steps/Fancor.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-uniform-rigidity-first"></a>
**Lean theorem** `ClusterFan.Uniform_rigidity_first` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

Theorem 4.1 for `m = 1`. It also says that `N` exists and is unique and that its spectral radius is greater than 2, and it excludes all sets and not only polytopes. `Theorem_B_a` says that the weights and the decoration in the hypotheses exist. The weights are twice the printed `ω_i`; this does not change the fan or the matrix `N`.

```lean
theorem ClusterFan.Uniform_rigidity_first : UniformBC.FANRAD.UNIT_FANRAD

def UniformBC.FANRAD.UNIT_FANRAD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    3 ≤ Fintype.card B →
      10 < Nat.card { t : W // cs.IsReflection t } →
        ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            (∃! N : Matrix B B ℝ, FANRHO.IsFanMatrix cs χ ω N) ∧
              ∀ (N : Matrix B B ℝ),
                FANRHO.IsFanMatrix cs χ ω N →
                  2 < spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) ∧
                    ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                      F74.IsDecoration cs χ k →
                        (∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                            FANPOLY.LinearOnCones cs χ ω k f →
                              ConvexOn ℝ Set.univ f →
                                ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f z = L z) ∧
                          (¬∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                                FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ∧
                            (¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ∧
                              ¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Uniform_rigidity_first' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `10 < Nat.card { t : W // cs.IsReflection t }`, `F74.IsFundamentalWeights M ω`.

The proof is in `Library/Uniform/Higher.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-uniform-rigidity-higher"></a>
**Lean theorem** `ClusterFan.Uniform_rigidity_higher` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

Theorem 4.1 for `m ≥ 2`. It also has the matrix for all pairs of angles with `hμ + 2φ = π`, and the existence, the uniqueness and the symmetries of the fan.

```lean
theorem ClusterFan.Uniform_rigidity_higher : UniformBC.FUSSNP.UNIT_FUSSNP

def UniformBC.FUSSNP.UNIT_FUSSNP : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (μ φ : ℝ),
              0 < φ →
                2 * φ ≤ μ →
                  ↑χ.order * μ + 2 * φ = Real.pi →
                    (∃! N : Matrix B B ℝ, UniformBC.FUSSNP.IsAngleMatrix cs χ μ φ ω N) ∧
                      (3 ≤ Fintype.card B →
                        4 < χ.order →
                          ∀ (N : Matrix B B ℝ),
                            UniformBC.FUSSNP.IsAngleMatrix cs χ μ φ ω N →
                              2 < spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)))) ∧
        ∀ (m : ℕ),
          2 ≤ m →
            (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), UniformBC.FUSSNP.IsClusterFan cs χ m Φ) ∧
              ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                UniformBC.FUSSNP.IsClusterFan cs χ m Φ →
                  (FUSSRED.IsFussFan cs χ m Φ ∧ FUSSRED.ConjInv χ m Φ ∧ ∀ c ∈ Φ, Finset.image (FUSSA1.zt χ m) c ∈ Φ) ∧
                    (∀ (ω : B → B →₀ ℝ) (N : Matrix B B ℝ),
                        F74.IsFundamentalWeights M ω →
                          UniformBC.FUSSNP.IsAngleMatrix cs χ (↑m * Real.pi / (↑m * ↑χ.order + 2))
                              (Real.pi / (↑m * ↑χ.order + 2)) ω N →
                            2 < spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) →
                              UniformBC.FUSSNP.NotPolytopal (UniformBC.FUSSNP.rays χ m) Φ) ∧
                      (3 ≤ Fintype.card B → 4 < χ.order → UniformBC.FUSSNP.NotPolytopal (UniformBC.FUSSNP.rays χ m) Φ)
```

Definitions of the project: [`UniformBC.FUSSNP.rays`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-rays), [`UniformBC.FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isclusterfan), [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSRED.IsFussFan`](VERIFY-DEFINITIONS.md#def-fussred-isfussfan), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`UniformBC.FUSSNP.NotPolytopal`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-notpolytopal), [`FUSSA1.zt`](VERIFY-DEFINITIONS.md#def-fussa1-zt), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`UniformBC.FUSSNP.IsAngleMatrix`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isanglematrix), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRED.ConjInv`](VERIFY-DEFINITIONS.md#def-fussred-conjinv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Uniform_rigidity_higher' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Uniform/Higher.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-2). Status: formal proof.

Note: m = 1: Lemma_9_8; m >= 2: Lemma_11_36.

<a id="thm-clusterfan-lemma-11-36"></a>
**Lean theorem** `ClusterFan.Lemma_11_36` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_36 : FUSSARM.L1136

def FUSSARM.L1136 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (t : ℤ) (i : B),
      FUSSPL.IsPl χ (t - 1, i) →
        (∃ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
            FUSSARM.Car χ t i X b ∧
              ∀ (X' : Finset (ℤ × B)) (b' : ℤ × B → ℝ), FUSSARM.Car χ t i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧
          ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
            FUSSARM.Car χ t i X b →
              (∀ x ∈ X, 1 ≤ t - x.1 ∧ t - x.1 ≤ ↑χ.order - 1) ∧
                (∃ (σ : ℤ × B → ℤ × B),
                    ∀ x ∈ X, σ x ∈ X ∧ σ (σ x) = x ∧ t - (σ x).1 = ↑χ.order - (t - x.1) ∧ b (σ x) = b x) ∧
                  ∀ a ∈ X, (∀ x ∈ X, x.1 ≤ a.1) → b a = -FANTRUNC.ip M (FUSSPL.dv χ (t + 1, i)) (FUSSPL.dv χ a)
```

Definitions of the project: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_36' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FUSSPL.IsPl χ (t - 1, i)`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-9-8"></a>
**Lean theorem** `ClusterFan.Lemma_9_8` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_8 : SEC9X.L98

def SEC9X.L98 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (t : ℤ) (i : B),
          FANPLACE.Pl χ (t - 1, i) →
            (∃ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
                SEC9X.Carr χ ω t i X b ∧
                  ∀ (X' : Finset (ℤ × B)) (b' : ℤ × B → ℝ), SEC9X.Carr χ ω t i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧
              ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
                SEC9X.Carr χ ω t i X b →
                  ((∀ x ∈ X, 2 ≤ SEC9X.tau t x ∧ SEC9X.tau t x ≤ ↑χ.order) ∧
                      (∃ (m : ℤ × B → ℤ × B),
                          ∀ x ∈ X,
                            m x ∈ X ∧
                              m (m x) = x ∧ SEC9X.tau t (m x) = ↑χ.order + 2 - SEC9X.tau t x ∧ b (m x) = b x) ∧
                        ∀ a ∈ X,
                          (∀ x ∈ X, x.1 ≤ a.1) → b a = -FANPLACE.ip M (FANPLACE.dd χ (t + 1, i)) (FANPLACE.dd χ a)) ∧
                    (∀ (j : B),
                        FANPLACE.Pl χ (t, j) →
                          FANPLACE.Gm M i j / (2 * Real.cos (SEC9X.th χ)) ≤ SEC9X.pij χ ω t X b i j ∧
                            ((∀ x ∈ X, 2 * SEC9X.tau t x = ↑χ.order + 2) →
                              SEC9X.pij χ ω t X b i j = Real.cos (SEC9X.th χ) * FANPLACE.Gm M i j)) ∧
                      (∀ x ∈ X, 0 < SEC9X.rx χ t b x) ∧
                        SEC9X.ez (-SEC9X.th χ) (FANPLACE.ll χ ω (t - 1, i)) +
                            SEC9X.ez (SEC9X.th χ) (FANPLACE.ll χ ω (t + 1, i)) =
                          ∑ j : B with FANPLACE.Pl χ (t, j),
                              SEC9X.pij χ ω t X b i j • SEC9X.ez 0 (FANPLACE.ll χ ω (t, j)) +
                            ∑ x ∈ X,
                              SEC9X.rx χ t b x • SEC9X.ez (-(↑(SEC9X.tau t x) * SEC9X.th χ)) (FANPLACE.ll χ ω x)
```

Definitions of the project: [`SEC9X.Carr`](VERIFY-DEFINITIONS.md#def-sec9x-carr), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`SEC9X.tau`](VERIFY-DEFINITIONS.md#def-sec9x-tau), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`SEC9X.pij`](VERIFY-DEFINITIONS.md#def-sec9x-pij), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`SEC9X.ez`](VERIFY-DEFINITIONS-3.md#def-sec9x-ez), [`SEC9X.th`](VERIFY-DEFINITIONS.md#def-sec9x-th), [`FANPLACE.Gm`](VERIFY-DEFINITIONS.md#def-fanplace-gm), [`SEC9X.rx`](VERIFY-DEFINITIONS.md#def-sec9x-rx), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_9_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANPLACE.Pl χ (t - 1, i)`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-3). Status: formal proof.

Note: m = 1: Lemma_9_8 (3); m >= 2: Lemma_11_37.

<a id="thm-clusterfan-lemma-11-37"></a>
**Lean theorem** `ClusterFan.Lemma_11_37` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_37 : FUSSARM.L1137

def FUSSARM.L1137 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (t : ℤ) (i : B),
          FUSSPL.IsPl χ (t - 1, i) →
            ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
              FUSSARM.Car χ t i X b →
                (∀ x ∈ X,
                    FUSSARM.th χ.order m + FUSSARM.ph χ.order m ≤ FUSSARM.tx χ.order m t x ∧
                      FUSSARM.tx χ.order m t x ≤ Real.pi - FUSSARM.th χ.order m - FUSSARM.ph χ.order m ∧
                        0 < Real.sin (FUSSARM.tx χ.order m t x) ∧ 0 < FUSSARM.qx χ.order m t b x) ∧
                  (∀ (S : Finset B),
                      (∀ (j : B), j ∈ S ↔ FUSSPL.IsPl χ (t, j)) →
                        FUSSARM.zp χ m (↑m * (t - 1) + 1) (FUSSPL.lv χ (t - 1, i), 0) +
                            FUSSARM.zp χ m (↑m * (t + 1) + 1) (FUSSPL.lv χ (t + 1, i), 0) =
                          ∑ j ∈ S, FUSSARM.pij χ m t X b i j • FUSSARM.zp χ m (↑m * t + 1) (FUSSPL.lv χ (t, j), 0) +
                            ∑ x ∈ X, FUSSARM.qx χ.order m t b x • FUSSARM.zp χ m (↑m * x.1) (FUSSPL.lv χ x, 0)) ∧
                    ∀ (j : B),
                      FUSSPL.IsPl χ (t, j) →
                        0 ≤ FUSSARM.pij χ m t X b i j ∧
                          (FUSSARM.Edge M i j → 0 < FUSSARM.pij χ m t X b i j) ∧
                            ((∀ x ∈ X, 2 * (t - x.1) = ↑χ.order) →
                              FUSSARM.pij χ m t X b i j = Real.cos (FUSSARM.th χ.order m) * FUSSARM.Gam M i j)
```

Definitions of the project: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.tx`](VERIFY-DEFINITIONS-2.md#def-fussarm-tx), [`FUSSARM.zp`](VERIFY-DEFINITIONS-2.md#def-fussarm-zp), [`FUSSARM.Gam`](VERIFY-DEFINITIONS-2.md#def-fussarm-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSARM.pij`](VERIFY-DEFINITIONS-2.md#def-fussarm-pij), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.qx`](VERIFY-DEFINITIONS-2.md#def-fussarm-qx), [`FUSSARM.Edge`](VERIFY-DEFINITIONS-2.md#def-fussarm-edge), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_37' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `FUSSPL.IsPl χ (t - 1, i)`, `FUSSARM.Car χ t i X b`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Lemma_9_8`: [statement](#thm-clusterfan-lemma-9-8).

## Lemma 4.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-4). Status: formal proof.

Note: m = 1: Lemma_9_9; m >= 2: Lemma_11_38.

<a id="thm-clusterfan-lemma-11-38"></a>
**Lean theorem** `ClusterFan.Lemma_11_38` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_38 : FUSSARM.L1138

def FUSSARM.L1138 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
          FUSSNP.IsClusterFan cs χ m Φ →
            ∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
              FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f →
                ConvexOn ℝ Set.univ f →
                  (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)),
                      f
                          (((F16.CoxeterSystem.geometricRepresentation cs) w) z.1,
                            ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2) =
                        f z) →
                    (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f (FUSSARM.zp χ m 1 z) = f z) →
                      ∀ (N : Matrix B B ℝ),
                        FUSSARM.IsNM χ m N →
                          ∀ (i : B),
                            0 ≤ f (TWM.fundW M i, 0) ∧
                              ∑ j : B, N i j * f (TWM.fundW M j, 0) ≤ 2 * f (TWM.fundW M i, 0)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan), [`FUSSARM.zp`](VERIFY-DEFINITIONS-2.md#def-fussarm-zp), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays), [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

```text
'ClusterFan.Lemma_11_38' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `FUSSNP.IsClusterFan cs χ m Φ`, `FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f`, `ConvexOn ℝ Set.univ f`, `∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), f (((F16.CoxeterSystem.geometricRepresentation cs) w) z.1, ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2) = f z`, `∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f (FUSSARM.zp χ m 1 z) = f z`, `FUSSARM.IsNM χ m N`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-9-9"></a>
**Lean theorem** `ClusterFan.Lemma_9_9` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_9 : SEC9X.L99

def SEC9X.L99 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (N : Matrix B B ℝ),
              SEC9X.IsN χ ω N →
                ∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                  ConvexOn ℝ Set.univ f →
                    FANPOLY.LinearOnCones cs χ ω k f →
                      (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)),
                          f
                              (((F16.CoxeterSystem.geometricRepresentation cs) w) z.1,
                                ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2) =
                            f z) →
                        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f ((ROTCM.rotL B (SEC9X.th χ)) z) = f z) →
                          ∀ (i : B),
                            0 ≤ f ((1 / 2) • ω i, 0) ∧
                              ∑ j : B, N i j * f ((1 / 2) • ω j, 0) ≤ 2 * f ((1 / 2) • ω i, 0)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`SEC9X.IsN`](VERIFY-DEFINITIONS.md#def-sec9x-isn), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`SEC9X.th`](VERIFY-DEFINITIONS.md#def-sec9x-th), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_9_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `SEC9X.IsN χ ω N`, `ConvexOn ℝ Set.univ f`, `FANPOLY.LinearOnCones cs χ ω k f`, `∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), f (((F16.CoxeterSystem.geometricRepresentation cs) w) z.1, ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2) = f z`, `∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f ((ROTCM.rotL B (SEC9X.th χ)) z) = f z`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-5). Status: formal proof.

Note: all m >= 1: Perron_row.

<a id="thm-clusterfan-lemma-11-39"></a>
**Lean theorem** `ClusterFan.Lemma_11_39` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_39 : FUSSARM.L1139

def FUSSARM.L1139 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ξ : B → ℝ),
      FUSSARM.IsXi M ξ →
        ∀ (t : ℤ) (i : B),
          FUSSPL.IsPl χ (t - 1, i) →
            ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
              FUSSARM.Car χ t i X b →
                (∀ (m : ℕ),
                    2 ≤ m →
                      ∀ (N : Matrix B B ℝ),
                        FUSSARM.IsNM χ m N →
                          (∑ j : B, N i j * ξ j =
                                (2 - FUSSARM.la χ.order m) * ξ i +
                                  ∑ x ∈ X,
                                    FUSSARM.qx χ.order m t b x * ξ x.2 *
                                      (1 - Real.cos (FUSSARM.tx χ.order m t x - ↑(t - x.1) * FUSSARM.ps χ.order)) ∧
                              (2 - FUSSARM.la χ.order m) * ξ i ≤ ∑ j : B, N i j * ξ j) ∧
                            ∀ (g : ℝ) (y : B → ℝ),
                              0 ≤ g →
                                (∀ (j : B), ξ j ≤ y j) →
                                  (∀ (j : B), (∃ x ∈ X, x.2 = j) → (1 + g) * ξ j ≤ y j) →
                                    (2 - FUSSARM.la χ.order m +
                                          2 * g * Real.sin (FUSSARM.th χ.order m) * Real.sin (FUSSARM.ps χ.order)) *
                                        ξ i ≤
                                      ∑ j : B, N i j * y j) ∧
                  (Even χ.order →
                    (∀ (j : B),
                        (∃ (w : W),
                            ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) =
                              F16.simpleRoot j) →
                          ξ j ≤ ξ i) →
                      ∀ x ∈ X, 2 * (t - x.1) = ↑χ.order)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.tx`](VERIFY-DEFINITIONS-2.md#def-fussarm-tx), [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm), [`FUSSARM.ps`](VERIFY-DEFINITIONS-2.md#def-fussarm-ps), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.la`](VERIFY-DEFINITIONS-2.md#def-fussarm-la), [`FUSSARM.IsXi`](VERIFY-DEFINITIONS-2.md#def-fussarm-isxi), [`FUSSARM.qx`](VERIFY-DEFINITIONS-2.md#def-fussarm-qx), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_39' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FUSSARM.IsXi M ξ`, `FUSSPL.IsPl χ (t - 1, i)`, `FUSSARM.Car χ t i X b`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-9-10"></a>
**Lean theorem** `ClusterFan.Lemma_9_10` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_10 : SEC9X.L910

def SEC9X.L910 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (v : B → ℝ), SEC9X.IsEig χ v) ∧
        ∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (N : Matrix B B ℝ),
              SEC9X.IsN χ ω N →
                ∀ (v : B → ℝ),
                  SEC9X.IsEig χ v →
                    ∀ (lam : ℝ),
                      lam =
                          2 - 2 * Real.cos (SEC9X.th χ) * Real.cos (SEC9X.ps χ) -
                            2 * Real.sin (SEC9X.th χ) * Real.sin (SEC9X.ps χ) →
                        ∀ (i : B),
                          (2 - lam) * v i ≤ ∑ j : B, N i j * v j ∧
                            ∀ (t : ℤ),
                              FANPLACE.Pl χ (t - 1, i) →
                                ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
                                  SEC9X.Carr χ ω t i X b →
                                    ((∀ x ∈ X, 2 * SEC9X.tau t x = ↑χ.order + 2) →
                                        ∑ j : B, N i j * v j = (2 - lam) * v i) ∧
                                      (Even χ.order →
                                        (∀ (j : B),
                                            (∃ (w : W),
                                                ((F16.CoxeterSystem.geometricRepresentation cs) w)
                                                    (F16.simpleRoot i) =
                                                  F16.simpleRoot j) →
                                              v j ≤ v i) →
                                          ∀ x ∈ X, 2 * SEC9X.tau t x = ↑χ.order + 2)
```

Definitions of the project: [`SEC9X.Carr`](VERIFY-DEFINITIONS.md#def-sec9x-carr), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`SEC9X.tau`](VERIFY-DEFINITIONS.md#def-sec9x-tau), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`SEC9X.IsEig`](VERIFY-DEFINITIONS-3.md#def-sec9x-iseig), [`SEC9X.ps`](VERIFY-DEFINITIONS-3.md#def-sec9x-ps), [`SEC9X.IsN`](VERIFY-DEFINITIONS.md#def-sec9x-isn), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`SEC9X.th`](VERIFY-DEFINITIONS.md#def-sec9x-th), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_9_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-perron-row"></a>
**Lean theorem** `ClusterFan.Perron_row` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Perron_row : FANMONE.L1139

def FANMONE.L1139 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ξ : B → ℝ),
      FUSSARM.IsXi M ξ →
        ∀ (t : ℤ) (i : B),
          FUSSPL.IsPl χ (t - 1, i) →
            ∀ (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
              FUSSARM.Car χ t i X b →
                (∀ (m : ℕ),
                    1 ≤ m →
                      ∀ (N : Matrix B B ℝ),
                        FUSSARM.IsNM χ m N →
                          (∑ j : B, N i j * ξ j =
                                (2 - FUSSARM.la χ.order m) * ξ i +
                                  ∑ x ∈ X,
                                    FUSSARM.qx χ.order m t b x * ξ x.2 *
                                      (1 - Real.cos (FUSSARM.tx χ.order m t x - ↑(t - x.1) * FUSSARM.ps χ.order)) ∧
                              (2 - FUSSARM.la χ.order m) * ξ i ≤ ∑ j : B, N i j * ξ j) ∧
                            ∀ (g : ℝ) (y : B → ℝ),
                              0 ≤ g →
                                (∀ (j : B), ξ j ≤ y j) →
                                  (∀ (j : B), (∃ x ∈ X, x.2 = j) → (1 + g) * ξ j ≤ y j) →
                                    (2 - FUSSARM.la χ.order m +
                                          2 * g * Real.sin (FUSSARM.th χ.order m) * Real.sin (FUSSARM.ps χ.order)) *
                                        ξ i ≤
                                      ∑ j : B, N i j * y j) ∧
                  (Even χ.order →
                    (∀ (j : B),
                        (∃ (w : W),
                            ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) =
                              F16.simpleRoot j) →
                          ξ j ≤ ξ i) →
                      ∀ x ∈ X, 2 * (t - x.1) = ↑χ.order)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.tx`](VERIFY-DEFINITIONS-2.md#def-fussarm-tx), [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm), [`FUSSARM.ps`](VERIFY-DEFINITIONS-2.md#def-fussarm-ps), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.la`](VERIFY-DEFINITIONS-2.md#def-fussarm-la), [`FUSSARM.IsXi`](VERIFY-DEFINITIONS-2.md#def-fussarm-isxi), [`FUSSARM.qx`](VERIFY-DEFINITIONS-2.md#def-fussarm-qx), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Perron_row' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FUSSARM.IsXi M ξ`, `FUSSPL.IsPl χ (t - 1, i)`, `FUSSARM.Car χ t i X b`.

The proof is in `Library/Steps/Fanmone.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-6). Status: formal proof.

<a id="thm-clusterfan-lemma-11-40"></a>
**Lean theorem** `ClusterFan.Lemma_11_40` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_40 : FUSSARM.L1140

def FUSSARM.L1140 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      3 ≤ Fintype.card B →
        ((∀ (i : B), ∑ j : B, FUSSARM.Gam M i j ^ 2 < 4) ∧
            (∀ (i j : B), FUSSARM.Edge M i j → M.M i j = 3 ∨ M.M i j = 4 ∨ M.M i j = 5) ∧
              ∀ (i j : B),
                ¬FUSSARM.BigN M i →
                  FUSSARM.Edge M i j → M.M i j ≠ 3 → FUSSARM.BigN M j ∧ ∀ (k : B), FUSSARM.Edge M i k → k = j) ∧
          (∀ (b : B),
              FUSSARM.BigN M b →
                (∀ (st : B → B), FUSSARM.IsStar χ st → st b = b) ∧
                  Even χ.order ∧
                    ∀ (t : ℤ) (X : Finset (ℤ × B)) (c : ℤ × B → ℝ),
                      FUSSPL.IsPl χ (t - 1, b) → FUSSARM.Car χ t b X c → ∀ x ∈ X, 2 * (t - x.1) = ↑χ.order) ∧
            (∀ (b : B),
                FUSSARM.BigN M b →
                  (∃ (r : ℕ) (e : ℕ → B), FUSSARM.IsArm M r e ∧ e (r + 1) = b) ∧
                    ∀ (r : ℕ) (e : ℕ → B),
                      FUSSARM.IsArm M r e →
                        e (r + 1) = b →
                          2 * r + 4 ≤ χ.order ∧
                            ∀ (ξ : B → ℝ),
                              FUSSARM.IsXi M ξ →
                                ∀ (k : ℕ),
                                  1 ≤ k →
                                    k ≤ r + 1 → ξ (e k) * FUSSARM.U χ.order (↑r + 1) = ξ b * FUSSARM.U χ.order ↑k) ∧
              ((∃ (b : B), FUSSARM.BigN M b) →
                  ∀ (i : B),
                    ¬FUSSARM.BigN M i →
                      (∀ (j : B), FUSSARM.Edge M i j → M.M i j = 3) →
                        ∃ (r : ℕ) (e : ℕ → B),
                          FUSSARM.IsArm M r e ∧
                            FUSSARM.BigN M (e (r + 1)) ∧
                              (∃! k : ℕ, 1 ≤ k ∧ k ≤ r ∧ e k = i) ∧
                                ∀ (r' : ℕ) (e' : ℕ → B),
                                  FUSSARM.IsArm M r' e' →
                                    FUSSARM.BigN M (e' (r' + 1)) →
                                      (∃ (k : ℕ), 1 ≤ k ∧ k ≤ r' ∧ e' k = i) →
                                        r' = r ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ r + 1 → e' k = e k) ∧
                ((∀ (b : B), ¬FUSSARM.BigN M b) →
                  (∀ (i j : B), FUSSARM.Edge M i j → M.M i j = 3) ∧
                    χ.order = Fintype.card B + 1 ∧
                      ∃ (e : ℕ → B),
                        (∀ (i : B), ∃! k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card B ∧ e k = i) ∧
                          ∀ (k l : ℕ),
                            1 ≤ k →
                              k ≤ Fintype.card B →
                                1 ≤ l → l ≤ Fintype.card B → (FUSSARM.Edge M (e k) (e l) ↔ l = k + 1 ∨ k = l + 1))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.U`](VERIFY-DEFINITIONS-2.md#def-fussarm-u), [`FUSSARM.IsArm`](VERIFY-DEFINITIONS-2.md#def-fussarm-isarm), [`FUSSARM.Gam`](VERIFY-DEFINITIONS-2.md#def-fussarm-gam), [`FUSSARM.BigN`](VERIFY-DEFINITIONS-2.md#def-fussarm-bign), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.IsStar`](VERIFY-DEFINITIONS-2.md#def-fussarm-isstar), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSARM.IsXi`](VERIFY-DEFINITIONS-2.md#def-fussarm-isxi), [`FUSSARM.Edge`](VERIFY-DEFINITIONS-2.md#def-fussarm-edge), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-7). Status: formal proof.

Note: m = 1: Lemma_9_11; m >= 2: Lemma_11_41.

<a id="thm-clusterfan-lemma-11-41"></a>
**Lean theorem** `ClusterFan.Lemma_11_41` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_41 : FUSSARM.L1141

def FUSSARM.L1141 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (r : ℕ) (e : ℕ → B),
      FUSSARM.IsArm M r e →
        (∀ k ≤ r,
            ∀ (s : ℤ),
              (FUSSPL.IsPl χ (s, e 1) →
                  FUSSARM.le χ e (s + ↑k) (k + 1) - FUSSARM.le χ e (s + ↑k + 1) k = FUSSPL.lv χ (s, e 1)) ∧
                (FUSSPL.IsPl χ (s + ↑k + 1, e 1) →
                  FUSSARM.le χ e (s + 1) (k + 1) - FUSSARM.le χ e s k = FUSSPL.lv χ (s + ↑k + 1, e 1))) ∧
          ∀ (st : B → B),
            FUSSARM.IsStar χ st →
              (∀ (m : ℕ),
                  2 ≤ m →
                    ∀ (N : Matrix B B ℝ),
                      FUSSARM.IsNM χ m N →
                        ∀ (k : ℕ),
                          1 ≤ k →
                            k ≤ r →
                              2 * k ≤ χ.order →
                                ∀ (y : B → ℝ),
                                  FUSSARM.T χ.order m ↑k * ∑ j : B, N (e k) j * y j =
                                    (FUSSARM.T χ.order m (↑k - 1) * y (e (k + 1)) +
                                        if k = 1 then 0 else FUSSARM.T χ.order m (↑k + 1) * y (e (k - 1))) +
                                      Real.sin (FUSSARM.th χ.order m) * (y (e 1) + y (st (e 1)))) ∧
                (2 * r + 4 ≤ χ.order →
                  ∀ (i : B),
                    (∀ (k : ℕ), 1 ≤ k → k ≤ r + 1 → e k ≠ i) →
                      (∀ (j : B), FUSSARM.Edge M i j ↔ j = e (r + 1)) →
                        (∀ (j : B), FUSSARM.Edge M (e (r + 1)) j ↔ j = e r ∨ j = i) →
                          M.M i (e (r + 1)) = 4 ∨ M.M i (e (r + 1)) = 5 →
                            ∀ (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ),
                              FUSSPL.IsPl χ (t - 1, i) → FUSSARM.Car χ t i X b → ∀ x ∈ X, x.2 = e 1 ∨ x.2 = st (e 1))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.IsArm`](VERIFY-DEFINITIONS-2.md#def-fussarm-isarm), [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSARM.IsStar`](VERIFY-DEFINITIONS-2.md#def-fussarm-isstar), [`FUSSARM.Car`](VERIFY-DEFINITIONS-2.md#def-fussarm-car), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.T`](VERIFY-DEFINITIONS-2.md#def-fussarm-t), [`FUSSARM.le`](VERIFY-DEFINITIONS-2.md#def-fussarm-le), [`FUSSARM.Edge`](VERIFY-DEFINITIONS-2.md#def-fussarm-edge), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_41' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FUSSARM.IsArm M r e`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-9-11"></a>
**Lean theorem** `ClusterFan.Lemma_9_11` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_11 : SEC9X.L911

def SEC9X.L911 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (N : Matrix B B ℝ),
          SEC9X.IsN χ ω N →
            ∀ (st : B → B),
              (∀ (i : B),
                  ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                    -F16.simpleRoot (st i)) →
                ∀ (T : ℕ → ℝ),
                  (∀ (k : ℕ), T k = Real.sin (↑k * SEC9X.th χ) / Real.sin (SEC9X.th χ)) →
                    ∀ (e : ℕ → B) (m : ℕ),
                      SEC9X.IsArm M e m →
                        ∀ (k : ℕ),
                          1 ≤ k →
                            k ≤ m →
                              2 * k ≤ χ.order →
                                ∀ (y : B → ℝ),
                                  T (k + 1) * ∑ j : B, N (e k) j * y j =
                                    (T k * y (e (k + 1)) + if 2 ≤ k then T (k + 2) * y (e (k - 1)) else 0) + y (e 1) +
                                      y (st (e 1))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`SEC9X.IsArm`](VERIFY-DEFINITIONS-3.md#def-sec9x-isarm), [`SEC9X.IsN`](VERIFY-DEFINITIONS.md#def-sec9x-isn), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SEC9X.th`](VERIFY-DEFINITIONS.md#def-sec9x-th), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_9_11' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `SEC9X.IsN χ ω N`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `∀ (k : ℕ), T k = Real.sin (↑k * SEC9X.th χ) / Real.sin (SEC9X.th χ)`, `SEC9X.IsArm M e m`, `1 ≤ k`, `k ≤ m`, `2 * k ≤ χ.order`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-8). Status: formal proof.

Note: all m >= 1: Recursions.

<a id="thm-clusterfan-lemma-11-42"></a>
**Lean theorem** `ClusterFan.Lemma_11_42` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_42 : FUSSARM.L1142

def FUSSARM.L1142 : Prop :=
∀ (h m : ℕ),
  2 ≤ h →
    2 ≤ m →
      (FUSSARM.Bj h m 0 = 0 ∧
          (∀ (j : ℕ), 1 ≤ j → 2 * j ≤ h → 0 < FUSSARM.Bj h m j) ∧
            ∀ (k : ℕ),
              1 ≤ k →
                FUSSARM.T h m (↑k - 1) * FUSSARM.Bj h m (k + 1) + FUSSARM.T h m (↑k + 1) * FUSSARM.Bj h m (k - 1) +
                    2 * Real.sin (FUSSARM.th h m) * FUSSARM.Bj h m 1 =
                  2 * FUSSARM.T h m ↑k * FUSSARM.Bj h m k) ∧
        (∀ j ≤ h, FUSSARM.Pj h m (h - j) = FUSSARM.Pj h m j) ∧
          FUSSARM.Pj h m 0 = 0 ∧
            (∀ (j : ℕ), 1 ≤ j → j ≤ h - 1 → 0 < FUSSARM.Pj h m j) ∧
              (5 ≤ h →
                ∀ (k : ℕ),
                  1 ≤ k →
                    2 * FUSSARM.T h m ↑k * FUSSARM.Pj h m k <
                      FUSSARM.T h m (↑k - 1) * FUSSARM.Pj h m (k + 1) +
                          FUSSARM.T h m (↑k + 1) * FUSSARM.Pj h m (k - 1) +
                        2 * Real.sin (FUSSARM.th h m) * FUSSARM.Pj h m 1)
```

Definitions of the project: [`FUSSARM.Bj`](VERIFY-DEFINITIONS-2.md#def-fussarm-bj), [`FUSSARM.Pj`](VERIFY-DEFINITIONS-2.md#def-fussarm-pj), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.T`](VERIFY-DEFINITIONS-2.md#def-fussarm-t).

```text
'ClusterFan.Lemma_11_42' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `2 ≤ h`, `2 ≤ m`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-recursions"></a>
**Lean theorem** `ClusterFan.Recursions` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Recursions : FANMONE.L1142

def FANMONE.L1142 : Prop :=
∀ (h m : ℕ),
  2 ≤ h →
    1 ≤ m →
      (FUSSARM.Bj h m 0 = 0 ∧
          (∀ (j : ℕ), 1 ≤ j → 2 * j ≤ h → 0 < FUSSARM.Bj h m j) ∧
            ∀ (k : ℕ),
              1 ≤ k →
                FUSSARM.T h m (↑k - 1) * FUSSARM.Bj h m (k + 1) + FUSSARM.T h m (↑k + 1) * FUSSARM.Bj h m (k - 1) +
                    2 * Real.sin (FUSSARM.th h m) * FUSSARM.Bj h m 1 =
                  2 * FUSSARM.T h m ↑k * FUSSARM.Bj h m k) ∧
        ((∀ j ≤ h, FUSSARM.Pj h m (h - j) = FUSSARM.Pj h m j) ∧
            FUSSARM.Pj h m 0 = 0 ∧
              (∀ (j : ℕ), 1 ≤ j → j ≤ h - 1 → 0 < FUSSARM.Pj h m j) ∧
                (5 ≤ h →
                  (m = 1 → 6 ≤ h) →
                    ∀ (k : ℕ),
                      1 ≤ k →
                        2 * FUSSARM.T h m ↑k * FUSSARM.Pj h m k <
                          FUSSARM.T h m (↑k - 1) * FUSSARM.Pj h m (k + 1) +
                              FUSSARM.T h m (↑k + 1) * FUSSARM.Pj h m (k - 1) +
                            2 * Real.sin (FUSSARM.th h m) * FUSSARM.Pj h m 1)) ∧
          (m = 1 →
            h ≤ 5 →
              ∀ (k : ℕ),
                1 ≤ k →
                  FUSSARM.T h m (↑k - 1) * FUSSARM.Pj h m (k + 1) + FUSSARM.T h m (↑k + 1) * FUSSARM.Pj h m (k - 1) +
                      2 * Real.sin (FUSSARM.th h m) * FUSSARM.Pj h m 1 <
                    2 * FUSSARM.T h m ↑k * FUSSARM.Pj h m k)
```

Definitions of the project: [`FUSSARM.Bj`](VERIFY-DEFINITIONS-2.md#def-fussarm-bj), [`FUSSARM.Pj`](VERIFY-DEFINITIONS-2.md#def-fussarm-pj), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.T`](VERIFY-DEFINITIONS-2.md#def-fussarm-t).

```text
'ClusterFan.Recursions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `2 ≤ h`, `1 ≤ m`.

The proof is in `Library/Steps/Fanmone.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-9). Status: formal proof.

Note: m >= 2, as printed.

<a id="thm-clusterfan-lemma-11-43"></a>
**Lean theorem** `ClusterFan.Lemma_11_43` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_43 : FUSSARM.L1143

def FUSSARM.L1143 : Prop :=
∀ (r h m : ℕ),
  1 ≤ r →
    2 * r + 4 ≤ h →
      2 ≤ m →
        (FUSSARM.th h m + FUSSARM.ph h m / 2 ≤ 5 / 4 * FUSSARM.th h m ∧ 5 / 4 * FUSSARM.th h m < Real.pi / 2) ∧
          (0 < FUSSARM.gg h m ∧
              FUSSARM.la h m ≤ 2 * FUSSARM.gg h m * Real.sin (FUSSARM.th h m) * Real.sin (FUSSARM.ps h)) ∧
            ((∀ (k : ℕ),
                  1 ≤ k →
                    k ≤ r + 1 → FUSSARM.U h ↑k / FUSSARM.U h (↑r + 1) ≤ FUSSARM.Bj h m k / FUSSARM.Bj h m (r + 1)) ∧
                (1 + FUSSARM.gg h m) * (FUSSARM.U h 1 / FUSSARM.U h (↑r + 1)) ≤
                  FUSSARM.Bj h m 1 / FUSSARM.Bj h m (r + 1)) ∧
              FUSSARM.la h m <
                Real.cos (FUSSARM.th h m) *
                  (FUSSARM.Bj h m r / FUSSARM.Bj h m (r + 1) - FUSSARM.U h ↑r / FUSSARM.U h (↑r + 1))
```

Definitions of the project: [`FUSSARM.ph`](VERIFY-DEFINITIONS-2.md#def-fussarm-ph), [`FUSSARM.Bj`](VERIFY-DEFINITIONS-2.md#def-fussarm-bj), [`FUSSARM.U`](VERIFY-DEFINITIONS-2.md#def-fussarm-u), [`FUSSARM.ps`](VERIFY-DEFINITIONS-2.md#def-fussarm-ps), [`FUSSARM.gg`](VERIFY-DEFINITIONS-2.md#def-fussarm-gg), [`FUSSARM.th`](VERIFY-DEFINITIONS-2.md#def-fussarm-th), [`FUSSARM.la`](VERIFY-DEFINITIONS-2.md#def-fussarm-la).

```text
'ClusterFan.Lemma_11_43' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ r`, `2 * r + 4 ≤ h`, `2 ≤ m`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 4.10

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-10). Status: formal proof.

Note: all m >= 1: Test_vector and Uniform_test_vector, which have the same statement. For m = 1 the proof of Test_vector uses another vector than the printed one; the proof of Uniform_test_vector uses the printed one. The two theorems are for each matrix with the defining property of N and do not say that it exists.

<a id="thm-clusterfan-proposition-11-44"></a>
**Lean theorem** `ClusterFan.Proposition_11_44` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_44 : FUSSARM.P1144

def FUSSARM.P1144 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      3 ≤ Fintype.card B →
        4 < χ.order →
          ∀ (m : ℕ),
            2 ≤ m →
              ∀ (N : Matrix B B ℝ),
                FUSSARM.IsNM χ m N →
                  ∃ (y : B → ℝ),
                    (∀ (i : B), 0 < y i) ∧
                      (∀ (i : B), 2 * y i ≤ ∑ j : B, N i j * y j) ∧ ∃ (i : B), 2 * y i < ∑ j : B, N i j * y j
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_11_44' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `4 < χ.order`, `2 ≤ m`, `FUSSARM.IsNM χ m N`.

The proof is in `Library/Steps/Fussarm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-test-vector"></a>
**Lean theorem** `ClusterFan.Test_vector` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Test_vector : FANMONE.P1144

def FANMONE.P1144 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      3 ≤ Fintype.card B →
        ∀ (m : ℕ),
          1 ≤ m →
            (m = 1 → 10 < Nat.card { t : W // cs.IsReflection t }) →
              (2 ≤ m → 4 < χ.order) →
                ∀ (N : Matrix B B ℝ),
                  FUSSARM.IsNM χ m N →
                    ∃ (y : B → ℝ),
                      (∀ (i : B), 0 < y i) ∧
                        (∀ (i : B), 2 * y i ≤ ∑ j : B, N i j * y j) ∧ ∃ (i : B), 2 * y i < ∑ j : B, N i j * y j
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSARM.IsNM`](VERIFY-DEFINITIONS-2.md#def-fussarm-isnm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Test_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `1 ≤ m`, `m = 1 → 10 < Nat.card { t : W // cs.IsReflection t }`, `2 ≤ m → 4 < χ.order`, `FUSSARM.IsNM χ m N`.

The proof is in `Library/Steps/Fanmone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-uniform-test-vector"></a>
**Lean theorem** `ClusterFan.Uniform_test_vector` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

The theorem is for each matrix with the defining property `IsNM` of `N`; it does not say that such a matrix exists. It gives a vector `y` as an existence statement, as the printed proposition does.

```lean
theorem ClusterFan.Uniform_test_vector : UniformBC.FANMONE.P1144

def UniformBC.FANMONE.P1144 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      3 ≤ Fintype.card B →
        ∀ (m : ℕ),
          1 ≤ m →
            (m = 1 → 10 < Nat.card { t : W // cs.IsReflection t }) →
              (2 ≤ m → 4 < χ.order) →
                ∀ (N : Matrix B B ℝ),
                  UniformBC.FUSSARM.IsNM χ m N →
                    ∃ (y : B → ℝ),
                      (∀ (i : B), 0 < y i) ∧
                        (∀ (i : B), 2 * y i ≤ ∑ j : B, N i j * y j) ∧ ∃ (i : B), 2 * y i < ∑ j : B, N i j * y j
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`UniformBC.FUSSARM.IsNM`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussarm-isnm), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Uniform_test_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `1 ≤ m`, `m = 1 → 10 < Nat.card { t : W // cs.IsReflection t }`, `2 ≤ m → 4 < χ.order`, `UniformBC.FUSSARM.IsNM χ m N`.

The proof is in `Library/Uniform/Higher.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 4.11

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-4-11). Status: formal proof.

Note: Lean has an equivalence: for a nonempty set P of linear functions the condition holds if and only if P is one point.

<a id="thm-clusterfan-coarser-fans"></a>
**Lean theorem** `ClusterFan.Coarser_fans` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Coarser_fans : QPOINT.UNIT_QPOINT

def QPOINT.UNIT_QPOINT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    3 ≤ Fintype.card B →
      ∀ (χ : F16.Bicolouring cs),
        (10 < Nat.card { t : W // cs.IsReflection t } →
            ∀ (ω : B → B →₀ ℝ),
              F74.IsFundamentalWeights M ω →
                ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                  F74.IsDecoration cs χ k →
                    ∀ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                      QPOINT.Coarsens (F74.xiRay χ k) (F74.Xi cs χ ω k) P ↔
                        ∃ (p : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), P = {p}) ∧
          (4 < χ.order →
            ∀ (m : ℕ),
              2 ≤ m →
                (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FUSSNP.IsClusterFan cs χ m Φ) ∧
                  ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                    FUSSNP.IsClusterFan cs χ m Φ →
                      ∀ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                        QPOINT.Coarsens (FUSSNP.rays χ m) Φ P ↔ ∃ (p : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), P = {p})
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`QPOINT.Coarsens`](VERIFY-DEFINITIONS-3.md#def-qpoint-coarsens), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Coarser_fans' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`.

The proof is in `Library/Steps/Qpoint.lean`, with a hand proof and a fidelity statement in the comments.

## Section 5.1: the facts (C1), (C2) and (C3)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-5-1-text). This text has no number. Status: formal proof.

In all seven theorems `Heights r Φ H f` is the setting: `Φ` is a complete simplicial fan in `X` with the vector `r v` on the ray `v`, `H v > 0`, and `f` is linear on each cone with `f (r v) = H v`.

<a id="thm-clusterfan-support-function"></a>
**Lean theorem** `ClusterFan.Support_function` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Support_function {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} (hF : F74.IsCompleteFan ⊤ r Φ)
  (hH : ∀ (v : ι), {v} ∈ Φ → 0 < H v) : ∃! f : X → ℝ, FANGAP.Heights r Φ H f
```

Definitions of the project: [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights).

```text
'ClusterFan.Support_function' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `F74.IsCompleteFan ⊤ r Φ`, `∀ (v : ι), {v} ∈ Φ → 0 < H v`.

The proof is in `Library/Steps/Geoconv.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-support-polytope"></a>
**Lean theorem** `ClusterFan.Support_polytope` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Support_polytope {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f) :
  (∀ l ∈ FANGAP.polyQ r Φ H, ∀ (z : X), l z ≤ f z) ∧
    SYMPOLYEQ.IsPolytope (FANGAP.polyQ r Φ H) ∧ SYMPOLYEQ.ZeroInside (FANGAP.polyQ r Φ H)
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`FANGAP.polyQ`](VERIFY-DEFINITIONS-5.md#def-fangap-polyq), [`SYMPOLYEQ.IsPolytope`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-ispolytope), [`SYMPOLYEQ.ZeroInside`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-zeroinside).

```text
'ClusterFan.Support_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `FANGAP.Heights r Φ H f`.

The proof is in `Library/Steps/Geoqpoly.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-convexity-c1"></a>
**Lean theorem** `ClusterFan.Convexity_C1` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Convexity_C1 {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f)
  (h : ∀ τ ∈ F1.facets Φ, ∀ τ' ∈ F1.facets Φ, FANGAP.CommonWall X τ τ' → FANGAP.Below r H f τ τ') :
  FUSSNP.StrictlyConvexOnFan r Φ f
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANGAP.CommonWall`](VERIFY-DEFINITIONS-5.md#def-fangap-commonwall), [`FANGAP.Below`](VERIFY-DEFINITIONS-5.md#def-fangap-below), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Convexity_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `FANGAP.Heights r Φ H f`, `∀ τ ∈ F1.facets Φ, ∀ τ' ∈ F1.facets Φ, FANGAP.CommonWall X τ τ' → FANGAP.Below r H f τ τ'`.

The proof is in `Library/Steps/Geoconv.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-convexity-c1-one-order"></a>
**Lean theorem** `ClusterFan.Convexity_C1_one_order` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Convexity_C1_one_order {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f)
  (h :
    ∀ τ ∈ F1.facets Φ,
      ∀ τ' ∈ F1.facets Φ, FANGAP.CommonWall X τ τ' → FANGAP.Below r H f τ τ' ∨ FANGAP.Below r H f τ' τ) :
  FUSSNP.StrictlyConvexOnFan r Φ f
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANGAP.CommonWall`](VERIFY-DEFINITIONS-5.md#def-fangap-commonwall), [`FANGAP.Below`](VERIFY-DEFINITIONS-5.md#def-fangap-below), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Convexity_C1_one_order' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `FANGAP.Heights r Φ H f`, `∀ τ ∈ F1.facets Φ, ∀ τ' ∈ F1.facets Φ, FANGAP.CommonWall X τ τ' → FANGAP.Below r H f τ τ' ∨ FANGAP.Below r H f τ' τ`.

The proof is in `Library/Steps/Geoconv.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-convexity-c1-printed"></a>
**Lean theorem** `ClusterFan.Convexity_C1_printed` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Convexity_C1_printed {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f)
  (h : ∀ τ ∈ F1.facets Φ, ∀ τ' ∈ F1.facets Φ, FANGAP.CommonWall X τ τ' → FANGAP.Below r H f τ τ') :
  FUSSNP.StrictlyConvexOnFan r Φ f
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANGAP.CommonWall`](VERIFY-DEFINITIONS-5.md#def-fangap-commonwall), [`FANGAP.Below`](VERIFY-DEFINITIONS-5.md#def-fangap-below), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Convexity_C1_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: those of the statement.

The proof is in `Library/Steps/Wallwalk.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-convexity-c1-one-order-printed"></a>
**Lean theorem** `ClusterFan.Convexity_C1_one_order_printed` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Convexity_C1_one_order_printed {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X]
  {ι : Type} [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f)
  (h :
    ∀ τ ∈ F1.facets Φ,
      ∀ τ' ∈ F1.facets Φ, FANGAP.CommonWall X τ τ' → FANGAP.Below r H f τ τ' ∨ FANGAP.Below r H f τ' τ) :
  FUSSNP.StrictlyConvexOnFan r Φ f
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANGAP.CommonWall`](VERIFY-DEFINITIONS-5.md#def-fangap-commonwall), [`FANGAP.Below`](VERIFY-DEFINITIONS-5.md#def-fangap-below), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Convexity_C1_one_order_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: those of the statement.

The proof is in `Library/Steps/Wallwalk.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-wall-orders"></a>
**Lean theorem** `ClusterFan.Wall_orders` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Wall_orders {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f)
  {τ τ' : Finset ι} (hτ : τ ∈ F1.facets Φ) (hτ' : τ' ∈ F1.facets Φ) (hw : FANGAP.CommonWall X τ τ')
  (h : FANGAP.Below r H f τ τ') : FANGAP.Below r H f τ' τ
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANGAP.CommonWall`](VERIFY-DEFINITIONS-5.md#def-fangap-commonwall), [`FANGAP.Below`](VERIFY-DEFINITIONS-5.md#def-fangap-below).

```text
'ClusterFan.Wall_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `FANGAP.Heights r Φ H f`, `τ ∈ F1.facets Φ`, `τ' ∈ F1.facets Φ`, `FANGAP.CommonWall X τ τ'`, `FANGAP.Below r H f τ τ'`.

The proof is in `Library/Steps/Geoconv.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-convexity-c2"></a>
**Lean theorem** `ClusterFan.Convexity_C2` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.Convexity_C2 {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} (S : FANGAP.Heights r Φ H f)
  (h :
    ∀ l ∈ FANGAP.polyQ r Φ H,
      Submodule.span ℝ (r '' {v : ι | {v} ∈ Φ ∧ l (r v) = H v}) = ⊤ →
        ∃ c ∈ Φ, ∀ (v : ι), v ∈ c ↔ {v} ∈ Φ ∧ l (r v) = H v) :
  FUSSNP.StrictlyConvexOnFan r Φ f
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`FANGAP.polyQ`](VERIFY-DEFINITIONS-5.md#def-fangap-polyq), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Convexity_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `FANGAP.Heights r Φ H f`, `∀ l ∈ FANGAP.polyQ r Φ H, Submodule.span ℝ (r '' {v : ι | {v} ∈ Φ ∧ l (r v) = H v}) = ⊤ → ∃ c ∈ Φ, ∀ (v : ι), v ∈ c ↔ {v} ∈ Φ ∧ l (r v) = H v`.

The proof is in `Library/Steps/Geoconv.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-normal-fan-c3"></a>
**Lean theorem** `ClusterFan.Normal_fan_C3` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

The space `X` is not zero (`Nontrivial X`), as in the printed text.

```lean
theorem ClusterFan.Normal_fan_C3 {X : Type} [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] {ι : Type}
  [LinearOrder ι] {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ} [Nontrivial X]
  (S : FANGAP.Heights r Φ H f) (hs : FUSSNP.StrictlyConvexOnFan r Φ f) :
  (SYMPOLYEQ.IsPolytope (FANGAP.polyQ r Φ H) ∧
      SYMPOLYEQ.ZeroInside (FANGAP.polyQ r Φ H) ∧
        SYMPOLYEQ.normalFan (FANGAP.polyQ r Φ H) = {K : Set X | ∃ c ∈ Φ, K = F74.coneOf r c}) ∧
    SYMPOLYEQ.IsPolytope {z : X | f z ≤ 1} ∧
      SYMPOLYEQ.ZeroInside {z : X | f z ≤ 1} ∧
        Set.extremePoints ℝ {z : X | f z ≤ 1} = {x : X | ∃ (v : ι), {v} ∈ Φ ∧ x = (H v)⁻¹ • r v} ∧
          SYMPOLYEQ.faceFan {z : X | f z ≤ 1} = {K : Set X | ∃ c ∈ Φ, K = F74.coneOf r c}
```

Definitions of the project: [`FANGAP.Heights`](VERIFY-DEFINITIONS-5.md#def-fangap-heights), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan), [`SYMPOLYEQ.IsPolytope`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-ispolytope), [`FANGAP.polyQ`](VERIFY-DEFINITIONS-5.md#def-fangap-polyq), [`SYMPOLYEQ.ZeroInside`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-zeroinside), [`SYMPOLYEQ.normalFan`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-normalfan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`SYMPOLYEQ.faceFan`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-facefan).

```text
'ClusterFan.Normal_fan_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ X`, `Nontrivial X`, `FANGAP.Heights r Φ H f`, `FUSSNP.StrictlyConvexOnFan r Φ f`.

The proof is in `Library/Steps/Geoconv.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 5.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-5-1). Status: formal proof.

Note: Rank_one_weight has the printed vectors, with the fundamental weight omega_1. In Rank_one_polytopal the vector is some nonzero vector of V; this theorem also has the fan of the linked pairs for m >= 2.

<a id="thm-clusterfan-rank-one-weight"></a>
**Lean theorem** `ClusterFan.Rank_one_weight` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

The hypothesis on `ω` says that `ω i` is the printed `ω_1`, for the form with `⟨α_1, α_1⟩ = 2`. "Regular" is stated in this way: the vertices are the `4m + 4` images of one vector under the powers of one rotation, and they have one length.

```lean
theorem ClusterFan.Rank_one_weight (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hB : Fintype.card B = 1) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (ω : B → B →₀ ℝ)
  (hω : ∀ (i j : B), 2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (ω i) = if j = i then 1 else 0)
  (i : B) :
  χ.order = 2 ∧
    Set.InjOn (fun (j : ℕ) ↦ (ROTCM.rotL B (Real.pi * ↑j / (↑m * ↑χ.order + 2))) (ω i, 0)) {j : ℕ | j < 4 * m + 4} ∧
      FUSSI2P.rayset cs χ m =
          (fun (j : ℕ) ↦ (ROTCM.rotL B (Real.pi * ↑j / (↑m * ↑χ.order + 2))) (ω i, 0)) '' {j : ℕ | j < 4 * m + 4} ∧
        (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FANONE.IsFan cs χ m Φ) ∧
          ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
            FANONE.IsFan cs χ m Φ →
              FUSSI2P.PolyAtRays cs χ m Φ ∧
                SYMPOLYEQ.IsPolytope ((convexHull ℝ) (FUSSI2P.rayset cs χ m)) ∧
                  SYMPOLYEQ.ZeroInside ((convexHull ℝ) (FUSSI2P.rayset cs χ m)) ∧
                    SYMPOLYEQ.faceFan ((convexHull ℝ) (FUSSI2P.rayset cs χ m)) =
                      {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ Φ, K = F74.coneOf (FUSSNP.rays χ m) c}
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FUSSI2P.rayset`](VERIFY-DEFINITIONS-2.md#def-fussi2p-rayset), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`FUSSI2P.PolyAtRays`](VERIFY-DEFINITIONS-2.md#def-fussi2p-polyatrays), [`SYMPOLYEQ.IsPolytope`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-ispolytope), [`SYMPOLYEQ.ZeroInside`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-zeroinside), [`SYMPOLYEQ.faceFan`](VERIFY-DEFINITIONS-5.md#def-sympolyeq-facefan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays).

```text
'ClusterFan.Rank_one_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B = 1`, `1 ≤ m`, `∀ (i j : B), 2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (ω i) = if j = i then 1 else 0`.

The proof is in `Library/Steps/Georankone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-rank-one-polytopal"></a>
**Lean theorem** `ClusterFan.Rank_one_polytopal` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Rank_one_polytopal : FUSSA1P.UNIT_FUSSA1POLY

def FUSSA1P.UNIT_FUSSA1POLY : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 1 →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FANONE.IsFan cs χ m Φ) ∧
            (∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANONE.IsFan cs χ m Φ → FUSSI2P.PolyAtRays cs χ m Φ) ∧
              (2 ≤ m →
                  (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FUSSNP.IsClusterFan cs χ m Φ) ∧
                    ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                      FUSSNP.IsClusterFan cs χ m Φ → FUSSI2P.PolyAtRays cs χ m Φ) ∧
                (FUSSI2P.rayset cs χ m).ncard = 4 * m + 4 ∧
                  ∃ (ω : B →₀ ℝ),
                    ω ≠ 0 ∧
                      FUSSI2P.rayset cs χ m =
                        {z : (B →₀ ℝ) × (B →₀ ℝ) | ∃ (j : ℤ), z = (ROTCM.rotL B (Real.pi * ↑j / (2 * ↑m + 2))) (ω, 0)}
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan), [`FUSSI2P.rayset`](VERIFY-DEFINITIONS-2.md#def-fussi2p-rayset), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`FUSSI2P.PolyAtRays`](VERIFY-DEFINITIONS-2.md#def-fussi2p-polyatrays), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

```text
'ClusterFan.Rank_one_polytopal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B = 1`, `1 ≤ m`.

The proof is in `Library/Steps/Fussa1poly.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 5.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-5-2). Status: formal proof.

Note: all m >= 1: Rank_two_polytopal, and Dihedral_polytopal with the Coxeter matrix of I_2(h); the other theorems are for m = 1.

<a id="thm-clusterfan-rank-two-polytopal"></a>
**Lean theorem** `ClusterFan.Rank_two_polytopal` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Rank_two_polytopal : FUSSI2P.UNIT_FUSSI2POLY

def FUSSI2P.UNIT_FUSSI2POLY : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 2 →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FANONE.IsFan cs χ m Φ) ∧
            (∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANONE.IsFan cs χ m Φ → FUSSI2P.PolyAtRays cs χ m Φ) ∧
              (2 ≤ m →
                (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FUSSNP.IsClusterFan cs χ m Φ) ∧
                  ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                    FUSSNP.IsClusterFan cs χ m Φ → FUSSI2P.PolyAtRays cs χ m Φ)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`FUSSI2P.PolyAtRays`](VERIFY-DEFINITIONS-2.md#def-fussi2p-polyatrays), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

```text
'ClusterFan.Rank_two_polytopal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B = 2`, `1 ≤ m`.

The proof is in `Library/Steps/Fussi2poly.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-dihedral-polytopal"></a>
**Lean theorem** `ClusterFan.Dihedral_polytopal` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Dihedral_polytopal : FUSSI2P.DIHEDRAL

def FUSSI2P.DIHEDRAL : Prop :=
∀ (h : ℕ),
  3 ≤ h →
    ∀ (W : Type) [inst : Group W] (cs : CoxeterSystem (CoxeterMatrix.I (h - 2)) W),
      ∃ (x : Finite W),
        Nat.card W = 2 * h ∧
          Nonempty (F16.Bicolouring cs) ∧
            ∀ (χ : F16.Bicolouring cs),
              χ.order = h ∧
                ∀ (m : ℕ),
                  1 ≤ m →
                    ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx (Fin 2))))),
                      FANONE.IsFan cs χ m Φ ∧ FUSSI2P.PolyAtRays cs χ m Φ
```

Definitions of the project: [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`FUSSI2P.PolyAtRays`](VERIFY-DEFINITIONS-2.md#def-fussi2p-polyatrays), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Dihedral_polytopal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `3 ≤ h`.

The proof is in `Library/Steps/Fussi2poly.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-9-2-a"></a>
**Lean theorem** `ClusterFan.Proposition_9_2_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_9_2_a : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Proposition_9_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-9-2-b"></a>
**Lean theorem** `ClusterFan.Proposition_9_2_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_9_2_b : FTDIH.UNIT_FTDIH

def FTDIH.UNIT_FTDIH : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 2 →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsDecoration cs χ k →
              FANPOLY.IsFaceFanOf cs χ ω k ((convexHull ℝ) (FTDIH.rays cs χ ω k)) ∧
                (∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                    FANPOLY.LinearOnCones cs χ ω k f ∧
                      FANPOLY.StrictlyConvex cs χ ω k f ∧
                        (∀ z ∈ FTDIH.rays cs χ ω k, f z = 1) ∧
                          (convexHull ℝ) (FTDIH.rays cs χ ω k) = {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1}) ∧
                  Set.extremePoints ℝ ((convexHull ℝ) (FTDIH.rays cs χ ω k)) = FTDIH.rays cs χ ω k ∧
                    ∃ (r : ℝ),
                      0 < r ∧
                        ∀ z ∈ FTDIH.rays cs χ ω k,
                          ((F16.CoxeterMatrix.geometricForm M) z.1) z.1 +
                              ((F16.CoxeterMatrix.geometricForm M) z.2) z.2 =
                            r
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FTDIH.rays`](VERIFY-DEFINITIONS-2.md#def-ftdih-rays), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_9_2_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B = 2`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Ftdih.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 5.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-5-3). Status: formal proof.

Note: Uniform_A3 is a second theorem with the same statement. In both, the set for the normal fan is given by inequalities, and that it is bounded is not stated; Classification says that the fan is the normal fan of the convex hull of a finite set.

<a id="thm-clusterfan-type-a3-polytopal"></a>
**Lean theorem** `ClusterFan.Type_A3_polytopal` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Type_A3_polytopal : A3POLY.UNIT_A3POLY

def A3POLY.UNIT_A3POLY : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : F16.Bicolouring cs)
  (m : ℕ),
  2 ≤ m →
    ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx (Fin 3))))),
      FUSSNP.IsClusterFan cs χ m Φ →
        (∀ (b : ℝ),
            Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2)) < b →
              b * (Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2))) < 2 →
                ∃ (f : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) → ℝ),
                  FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f ∧
                    FUSSNP.StrictlyConvexOnFan (FUSSNP.rays χ m) Φ f ∧
                      (∀ (k : ℤ) (g : W) (i : Fin 3), f (A3POLY.zv cs m k g i) = A3POLY.hgt b i) ∧
                        {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                              ∃ (k : ℤ) (g : W) (i : Fin 3), z = (A3POLY.hgt b i)⁻¹ • A3POLY.zv cs m k g i}.Finite ∧
                          (∀ (z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)),
                              f z ≤ 1 ↔
                                z ∈
                                  (convexHull ℝ)
                                    {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                                      ∃ (k : ℤ) (g : W) (i : Fin 3), z = (A3POLY.hgt b i)⁻¹ • A3POLY.zv cs m k g i}) ∧
                            FUSSNP.IsFaceFan (FUSSNP.rays χ m) Φ
                                ((convexHull ℝ)
                                  {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                                    ∃ (k : ℤ) (g : W) (i : Fin 3), z = (A3POLY.hgt b i)⁻¹ • A3POLY.zv cs m k g i}) ∧
                              (∀ (k : ℤ) (g : W) (i : Fin 3),
                                  (A3POLY.hgt b i)⁻¹ • A3POLY.zv cs m k g i ∈
                                    Set.extremePoints ℝ
                                      ((convexHull ℝ)
                                        {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                                          ∃ (k : ℤ) (g : W) (i : Fin 3),
                                            z = (A3POLY.hgt b i)⁻¹ • A3POLY.zv cs m k g i})) ∧
                                FUSSNP.IsNormalFan (FUSSNP.rays χ m) Φ
                                  {L : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ |
                                    ∀ (k : ℤ) (g : W) (i : Fin 3), L (A3POLY.zv cs m k g i) ≤ A3POLY.hgt b i}) ∧
          Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2)) < √2 ∧
            √2 * (Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2))) < 2
```

Definitions of the project: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-strictlyconvexonfan), [`FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS.md#def-fussnp-isclusterfan), [`FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS.md#def-fussnp-isfacefan), [`FUSSNP.rays`](VERIFY-DEFINITIONS.md#def-fussnp-rays), [`A3POLY.hgt`](VERIFY-DEFINITIONS-2.md#def-a3poly-hgt), [`A3POLY.zv`](VERIFY-DEFINITIONS-2.md#def-a3poly-zv), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS.md#def-fussnp-linearonfan), [`FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS.md#def-fussnp-isnormalfan).

```text
'ClusterFan.Type_A3_polytopal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `2 ≤ m`, `FUSSNP.IsClusterFan cs χ m Φ`.

The proof is in `Library/Steps/A3poly.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-uniform-a3"></a>
**Lean theorem** `ClusterFan.Uniform_A3` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

The nodes are `0`, `1`, `2`, and `1` is the middle node. The convex hull is given by its finite set of points. The set for the normal fan is given by its inequalities, and this theorem does not say that it is bounded. `Classification` says that the fan is the normal fan of the convex hull of a finite set.

```lean
theorem ClusterFan.Uniform_A3 : UniformBC.PathRealization.PathHeights

def UniformBC.PathRealization.PathHeights : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : F16.Bicolouring cs)
  (m : ℕ),
  2 ≤ m →
    ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx (Fin 3))))),
      UniformBC.FUSSNP.IsClusterFan cs χ m Φ →
        (∀ (b : ℝ),
            Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2)) < b →
              b * (Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2))) < 2 →
                ∃ (f : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) → ℝ),
                  UniformBC.FUSSNP.LinearOnFan (UniformBC.FUSSNP.rays χ m) Φ f ∧
                    UniformBC.FUSSNP.StrictlyConvexOnFan (UniformBC.FUSSNP.rays χ m) Φ f ∧
                      (∀ (k : ℤ) (g : W) (i : Fin 3),
                          f (UniformBC.PathRealization.zv cs m k g i) = UniformBC.PathRealization.hgt b i) ∧
                        {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                              ∃ (k : ℤ) (g : W) (i : Fin 3),
                                z =
                                  (UniformBC.PathRealization.hgt b i)⁻¹ •
                                    UniformBC.PathRealization.zv cs m k g i}.Finite ∧
                          (∀ (z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)),
                              f z ≤ 1 ↔
                                z ∈
                                  (convexHull ℝ)
                                    {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                                      ∃ (k : ℤ) (g : W) (i : Fin 3),
                                        z =
                                          (UniformBC.PathRealization.hgt b i)⁻¹ •
                                            UniformBC.PathRealization.zv cs m k g i}) ∧
                            UniformBC.FUSSNP.IsFaceFan (UniformBC.FUSSNP.rays χ m) Φ
                                ((convexHull ℝ)
                                  {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                                    ∃ (k : ℤ) (g : W) (i : Fin 3),
                                      z =
                                        (UniformBC.PathRealization.hgt b i)⁻¹ •
                                          UniformBC.PathRealization.zv cs m k g i}) ∧
                              (∀ (k : ℤ) (g : W) (i : Fin 3),
                                  (UniformBC.PathRealization.hgt b i)⁻¹ • UniformBC.PathRealization.zv cs m k g i ∈
                                    Set.extremePoints ℝ
                                      ((convexHull ℝ)
                                        {z : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) |
                                          ∃ (k : ℤ) (g : W) (i : Fin 3),
                                            z =
                                              (UniformBC.PathRealization.hgt b i)⁻¹ •
                                                UniformBC.PathRealization.zv cs m k g i})) ∧
                                UniformBC.FUSSNP.IsNormalFan (UniformBC.FUSSNP.rays χ m) Φ
                                  {L : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ |
                                    ∀ (k : ℤ) (g : W) (i : Fin 3),
                                      L (UniformBC.PathRealization.zv cs m k g i) ≤
                                        UniformBC.PathRealization.hgt b i}) ∧
          Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2)) < √2 ∧
            √2 * (Real.sin (↑m * Real.pi / (4 * ↑m + 2)) + Real.cos (↑m * Real.pi / (4 * ↑m + 2))) < 2
```

Definitions of the project: [`UniformBC.FUSSNP.rays`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-rays), [`UniformBC.FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isclusterfan), [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`UniformBC.FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-linearonfan), [`UniformBC.PathRealization.zv`](VERIFY-DEFINITIONS-6.md#def-uniformbc-pathrealization-zv), [`UniformBC.FUSSNP.IsFaceFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isfacefan), [`UniformBC.PathRealization.hgt`](VERIFY-DEFINITIONS-6.md#def-uniformbc-pathrealization-hgt), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`UniformBC.FUSSNP.IsNormalFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isnormalfan), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`UniformBC.FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Uniform_A3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `2 ≤ m`, `UniformBC.FUSSNP.IsClusterFan cs χ m Φ`.

The proof is in `Library/Uniform/Higher.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 5.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-5-4). Status: formal proof.

Note: as printed, for each rank n >= 1 and each m >= 2; Lean also says that the function exists and is unique. No theorem in the list says that some heights satisfy the condition on the distances.

<a id="thm-clusterfan-distance-test"></a>
**Lean theorem** `ClusterFan.Distance_test` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

`DistanceRule n m H` is the condition of the lemma, for all linear functions `λ` below the heights. The theorem also says that the function `f` exists and is unique. No theorem in the list says that some heights satisfy the condition.

```lean
theorem ClusterFan.Distance_test (n : ℕ) (hn : 1 ≤ n) (W : Type) [Group W] [Finite W]
  (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) (H : ℕ → ℝ)
  (hpos : ∀ (i : ℕ), 1 ≤ i → i < n + 1 → 0 < H i) (hsym : ∀ (i : ℕ), 1 ≤ i → i < n + 1 → H i = H (n + 1 - i))
  (hd : UniformBC.Distance.DistanceRule n m H) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx (Fin n)))))
  (hΦ : UniformBC.FUSSNP.IsClusterFan cs χ m Φ) :
  ∃ (f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ),
    (UniformBC.FUSSNP.LinearOnFan (UniformBC.FUSSNP.rays χ m) Φ f ∧
        ∀ (S : Finset (Fin (n + 1))),
          0 < S.card → S.card < n + 1 → ∀ (k : ℤ), f (UniformBC.Distance.zS m k S) = H S.card) ∧
      (∀ (f' : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ),
          UniformBC.FUSSNP.LinearOnFan (UniformBC.FUSSNP.rays χ m) Φ f' →
            (∀ (S : Finset (Fin (n + 1))),
                0 < S.card → S.card < n + 1 → ∀ (k : ℤ), f' (UniformBC.Distance.zS m k S) = H S.card) →
              f' = f) ∧
        UniformBC.FUSSNP.StrictlyConvexOnFan (UniformBC.FUSSNP.rays χ m) Φ f
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`UniformBC.Distance.DistanceRule`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-distancerule), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`UniformBC.FUSSNP.IsClusterFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-isclusterfan), [`UniformBC.FUSSNP.LinearOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-linearonfan), [`UniformBC.FUSSNP.rays`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-rays), [`UniformBC.Distance.zS`](VERIFY-DEFINITIONS-6.md#def-uniformbc-distance-zs), [`UniformBC.FUSSNP.StrictlyConvexOnFan`](VERIFY-DEFINITIONS-6.md#def-uniformbc-fussnp-strictlyconvexonfan).

```text
'ClusterFan.Distance_test' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ n`, `Finite W`, `2 ≤ m`, `∀ (i : ℕ), 1 ≤ i → i < n + 1 → 0 < H i`, `∀ (i : ℕ), 1 ≤ i → i < n + 1 → H i = H (n + 1 - i)`, `UniformBC.Distance.DistanceRule n m H`, `UniformBC.FUSSNP.IsClusterFan cs χ m Φ`.

The proof is in `Library/Uniform/Distance.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 6.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-6-1). Status: formal proof.

Note: (b) and (c) for every n are also in Proposition_9_20_b.

- `ClusterFan.Proposition_9_20_b`: [entry 1.15](VERIFY.md#entry-1-15).

- `ClusterFan.Theorem_9_17_a`: [statement](#thm-clusterfan-theorem-9-17-a).

- `ClusterFan.Theorem_9_17_b`: [statement](#thm-clusterfan-theorem-9-17-b).

- `ClusterFan.Theorem_9_17_c`: [statement](#thm-clusterfan-theorem-9-17-c).

- `ClusterFan.Theorem_9_17_d`: [statement](#thm-clusterfan-theorem-9-17-d).

- `ClusterFan.Theorem_9_17_e`: [statement](#thm-clusterfan-theorem-9-17-e).

- `ClusterFan.Theorem_9_17_f`: [statement](#thm-clusterfan-theorem-9-17-f).

## Theorem 6.2 (three types)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-6-2). Status: formal proof.

Note: Uniform_polytopes has the statements (2) and (3), and Uniform_heights has the statement (4), for each group with n >= 3 and at most 10 reflections, with proofs that use no list of types; for these groups statement (1) is in Uniform_first_level.

- `ClusterFan.Theorem_9_18_a`: [statement](#thm-clusterfan-theorem-9-18-a).

- `ClusterFan.Theorem_9_18_b`: [statement](#thm-clusterfan-theorem-9-18-b).

- `ClusterFan.Theorem_9_18_c`: [statement](#thm-clusterfan-theorem-9-18-c).

- `ClusterFan.Theorem_9_18_d`: [statement](#thm-clusterfan-theorem-9-18-d).

<a id="thm-clusterfan-uniform-polytopes"></a>
**Lean theorem** `ClusterFan.Uniform_polytopes` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

Statements (2) and (3) of Theorem 6.1, for each group with `n ≥ 3` and at most 10 reflections. Statement (1) is in `Uniform_first_level` and statement (4) is in `Uniform_heights`. `Theorem_B_a` says that the weights and the decoration in the hypotheses exist. The weights are twice the printed `ω_i`; this does not change the fan or the matrix `N`.

```lean
theorem ClusterFan.Uniform_polytopes (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hc : 3 ≤ Fintype.card B) (χ : F16.Bicolouring cs)
  (ω : B → B →₀ ℝ) (hω : F74.IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
  (hk : F74.IsDecoration cs χ k) (h10 : Nat.card { t : W // cs.IsReflection t } ≤ 10) :
  (∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))),
      ((∃ (S : Set ((B →₀ ℝ) × (B →₀ ℝ))), S.Finite ∧ P = (convexHull ℝ) S) ∧
          ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), ∃ (t : ℝ), 0 < t ∧ t • z ∈ P) ∧
        FANPOLY.IsFaceFanOf cs χ ω k P) ∧
    ∃ (S : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), S.Finite ∧ FANPOLY.IsNormalFanOf cs χ ω k ((convexHull ℝ) S)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof).

```text
'ClusterFan.Uniform_polytopes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `Nat.card { t : W // cs.IsReflection t } ≤ 10`.

The proof is in `Library/Uniform/Polytope.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-uniform-heights"></a>
**Lean theorem** `ClusterFan.Uniform_heights` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

Statement (4) of Theorem 6.1, for each group with `n ≥ 3` and at most 10 reflections, and the vector as an existence statement. The numbers of the printed vector are not in this statement. The matrix `N` is the same for both colourings.

```lean
theorem ClusterFan.Uniform_heights (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hc : 3 ≤ Fintype.card B)
  (hr : Nat.card { t : W // cs.IsReflection t } ≤ 10) :
  ∃ (N : Matrix B B ℝ) (f : B → ℝ),
    (∀ (i : B), 0 < f i) ∧
      (∀ (i : B), ∑ j : B, N i j * f j < 2 * f i) ∧
        spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2 ∧
          ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
            F74.IsFundamentalWeights M ω →
              (∀ (A : Matrix B B ℝ), FANRHO.IsFanMatrix cs χ ω A ↔ A = N) ∧ FANROWCERT.IsHeight cs ω N f
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight).

```text
'ClusterFan.Uniform_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `Nat.card { t : W // cs.IsReflection t } ≤ 10`.

The proof is in `Library/Uniform/Small.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 6.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-6-3). Status: formal proof.

Note: each W: Proposition_9_20_a. Uniform_sufficiency is a second theorem, only for n >= 3.

<a id="thm-clusterfan-proposition-9-20-a"></a>
**Lean theorem** `ClusterFan.Proposition_9_20_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_9_20_a : FANSTART.UNIT_FANSTART

def FANSTART.UNIT_FANSTART : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [inst_3 : Finite W]
  (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (N : Matrix B B ℝ),
              FANRHO.IsFanMatrix cs χ ω N →
                FANO3.START cs χ ω k N ∧
                  FANROWCERT.O1 cs χ ω N ∧
                    (∀ (H : B → ℝ),
                        FANROWCERT.IsHeight cs ω N H →
                          FANTHM2.Mid cs χ ω k H ∧ FANO3.AllPairs cs χ ω k H ∧ FANTHM2.ConvexHeight cs χ ω k H) ∧
                      ((∃ (H : B → ℝ), FANROWCERT.IsHeight cs ω N H) ↔
                          spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                        ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P) ↔
                            spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                          ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ↔
                              spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
                            ((∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
                                FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ↔
                              spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2)
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANO3.AllPairs`](VERIFY-DEFINITIONS-2.md#def-fano3-allpairs), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANROWCERT.O1`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-o1), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`FANTHM2.Mid`](VERIFY-DEFINITIONS-2.md#def-fanthm2-mid), [`FANO3.START`](VERIFY-DEFINITIONS-2.md#def-fano3-start), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANTHM2.ConvexHeight`](VERIFY-DEFINITIONS-2.md#def-fanthm2-convexheight), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_9_20_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANRHO.IsFanMatrix cs χ ω N`.

The proof is in `Library/Steps/Fanstartall.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Proposition_9_20_b`: [entry 1.15](VERIFY.md#entry-1-15).

<a id="thm-clusterfan-uniform-sufficiency"></a>
**Lean theorem** `ClusterFan.Uniform_sufficiency` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

**Only for `n ≥ 3`.** The printed proposition is for each `W`; `Proposition_9_20_a` covers the ranks 1 and 2 also. In the equivalences `P` is some set; the first clause gives the polytopes. `Theorem_B_a` says that the weights and the decoration in the hypotheses exist. The weights are twice the printed `ω_i`; this does not change the fan or the matrix `N`.

```lean
theorem ClusterFan.Uniform_sufficiency (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hc : 3 ≤ Fintype.card B) (χ : F16.Bicolouring cs)
  (ω : B → B →₀ ℝ) (hω : F74.IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
  (hk : F74.IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : FANRHO.IsFanMatrix cs χ ω N) :
  (∀ (H : B → ℝ), FANROWCERT.IsHeight cs ω N H → FANTHM2.ConvexHeight cs χ ω k H) ∧
    ((∃ (H : B → ℝ), FANROWCERT.IsHeight cs ω N H) ↔ spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
      ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P) ↔
          spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
        ((∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ↔
            spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2) ∧
          ((∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ), FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ↔
            spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`FANROWCERT.IsHeight`](VERIFY-DEFINITIONS-2.md#def-fanrowcert-isheight), [`FANTHM2.ConvexHeight`](VERIFY-DEFINITIONS-2.md#def-fanthm2-convexheight), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex).

```text
'ClusterFan.Uniform_sufficiency' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANRHO.IsFanMatrix cs χ ω N`.

The proof is in `Library/Uniform/Sufficiency.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 6.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-6-4). Status: formal proof.

Note: Lean also says that h >= 4.

<a id="thm-clusterfan-small-diagrams"></a>
**Lean theorem** `ClusterFan.Small_diagrams` (import `ClusterFan.Separate`). New in `cluster-fan-v1.3`.

The first two clauses are the equivalences; `IsEndPath M r d e` says that `e` numbers the diagram as the path of condition (3). The last clause has the two formulas. The bound `4 ≤ h` is not in the printed lemma.

```lean
theorem ClusterFan.Small_diagrams (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hc : 3 ≤ Fintype.card B) (χ : F16.Bicolouring cs) :
  (Fintype.card B * χ.order ≤ 20 ↔ (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    (Fintype.card B * χ.order ≤ 20 ↔ ∃ (r : ℕ) (d : ℕ) (e : ℕ → B), UniformFan.IsEndPath M r d e ∧ r + d ≤ 2) ∧
      4 ≤ χ.order ∧
        ∀ (r d : ℕ) (e : ℕ → B),
          UniformFan.IsEndPath M r d e →
            r + d ≤ 2 → χ.order = r + 3 + d * (r + 1) ∧ (Fintype.card B - 2) * (χ.order - 4) = 2 * (r + d - 1)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`UniformFan.IsEndPath`](VERIFY-DEFINITIONS-6.md#def-uniformfan-isendpath).

```text
'ClusterFan.Small_diagrams' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`.

The proof is in `Library/Uniform/Shape.lean`, with a hand proof and a fidelity statement in the comments.

## Question 7.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-7-1). Status: question of the paper. Its last sentence is a claim, with a formal proof.

Note: a question, with one claim: the last sentence is No_symmetric_polytope, and No_symmetric_polytope_data says that the data in its hypotheses exist. The other theorems are the known facts that the text states.

<a id="thm-clusterfan-no-symmetric-polytope"></a>
**Lean theorem** `ClusterFan.No_symmetric_polytope` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

The dimension of `X` is not assumed. `No_symmetric_polytope_data` says that the colouring, the weights and the decoration in the hypotheses exist.

```lean
theorem ClusterFan.No_symmetric_polytope (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (hn : 3 ≤ Fintype.card B)
  (hA3 : ¬FUSSCLASS.OfType M (CoxeterMatrix.A 3)) (hA4 : ¬FUSSCLASS.OfType M (CoxeterMatrix.A 4))
  (hB3 : ¬FUSSCLASS.OfType M (CoxeterMatrix.B 3)) (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ)
  (hω : F74.IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : F74.IsDecoration cs χ k)
  (X : Type) [AddCommGroup X] [_root_.Module ℝ X] [FiniteDimensional ℝ X] (φ : F74.XiVtx B → X) (P : Set X)
  (hP : SYMPOLY.IsBoundaryIso (F74.Xi cs χ ω k) φ P) :
  ¬∃ (S : W → X →ᵃ[ℝ] X) (Z : X →ᵃ[ℝ] X) (C : X →ᵃ[ℝ] X),
      (∀ (w : W), SYMPOLY.ActsAs cs χ ω k φ (FANZETA.wmul cs w) ⇑(S w)) ∧
        SYMPOLY.ActsAs cs χ ω k φ (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ FANZETA.zmul χ (FANZETA.zmul χ z)) ⇑Z ∧
          SYMPOLY.ActsAs cs χ ω k φ FANZETA.conj ⇑C
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSCLASS.OfType`](VERIFY-DEFINITIONS.md#def-fussclass-oftype), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`SYMPOLY.IsBoundaryIso`](VERIFY-DEFINITIONS-3.md#def-sympoly-isboundaryiso), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`SYMPOLY.ActsAs`](VERIFY-DEFINITIONS-3.md#def-sympoly-actsas), [`FANZETA.wmul`](VERIFY-DEFINITIONS.md#def-fanzeta-wmul), [`FANZETA.zmul`](VERIFY-DEFINITIONS.md#def-fanzeta-zmul), [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj).

```text
'ClusterFan.No_symmetric_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `¬FUSSCLASS.OfType M (CoxeterMatrix.A 3)`, `¬FUSSCLASS.OfType M (CoxeterMatrix.A 4)`, `¬FUSSCLASS.OfType M (CoxeterMatrix.B 3)`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FiniteDimensional ℝ X`, `SYMPOLY.IsBoundaryIso (F74.Xi cs χ ω k) φ P`.

The proof is in `Library/Steps/Geolastq.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-no-symmetric-polytope-data"></a>
**Lean theorem** `ClusterFan.No_symmetric_polytope_data` (import `ClusterFan.Separate`). New in `cluster-fan-v1.2`.

```lean
theorem ClusterFan.No_symmetric_polytope_data (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) :
  Nonempty (F16.Bicolouring cs) ∧
    (∃ (ω : B → B →₀ ℝ), F74.IsFundamentalWeights M ω) ∧
      ∀ (χ : F16.Bicolouring cs), ∃ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))), F74.IsDecoration cs χ k
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration).

```text
'ClusterFan.No_symmetric_polytope_data' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Geolastq.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-5-a"></a>
**Lean theorem** `ClusterFan.Question_8_5_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_5_a : REM8.OCTAGON

def REM8.OCTAGON : Prop :=
∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (ω : Fin 1 → Fin 1 →₀ ℝ),
  F74.IsFundamentalWeights M ω →
    ∀ (k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      F74.IsDecoration cs χ k →
        χ.order = 2 ∧
          (FTDIH.rays cs χ ω k = Set.range fun (j : Fin 8) ↦ FANREAL.zpw χ ↑↑j ((1 / 2) • ω 0, 0)) ∧
            (Function.Injective fun (j : Fin 8) ↦ FANREAL.zpw χ ↑↑j ((1 / 2) • ω 0, 0)) ∧
              Set.extremePoints ℝ ((convexHull ℝ) (FTDIH.rays cs χ ω k)) = FTDIH.rays cs χ ω k ∧
                FANPOLY.IsFaceFanOf cs χ ω k ((convexHull ℝ) (FTDIH.rays cs χ ω k))
```

Definitions of the project: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FTDIH.rays`](VERIFY-DEFINITIONS-2.md#def-ftdih-rays), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-5-b"></a>
**Lean theorem** `ClusterFan.Question_8_5_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_5_b : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Question_8_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-5-c"></a>
**Lean theorem** `ClusterFan.Question_8_5_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_5_c : FANATYPEA.UNIT_FANATYPEA
```

This is the same proposition as in `ClusterFan.Theorem_9_17_c`: [statement](#thm-clusterfan-theorem-9-17-c).

```text
'ClusterFan.Question_8_5_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ n`, `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.A n) ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanatypea.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-5-d"></a>
**Lean theorem** `ClusterFan.Question_8_5_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_5_d : FANB3H.TYPEB3
```

This is the same proposition as in `ClusterFan.Theorem_9_18_c`: [statement](#thm-clusterfan-theorem-9-18-c).

```text
'ClusterFan.Question_8_5_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.B 3) ω`.

The proof is in `Library/Steps/Fanb3h.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-5-e"></a>
**Lean theorem** `ClusterFan.Question_8_5_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_5_e : FANTIGHT.UNIT_FANTIGHT
```

This is the same proposition as in `ClusterFan.Theorem_9_17_e`: [statement](#thm-clusterfan-theorem-9-17-e).

```text
'ClusterFan.Question_8_5_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fantight.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-5-f"></a>
**Lean theorem** `ClusterFan.Question_8_5_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_5_f : FANB3H.ONLY

def FANB3H.ONLY : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    3 ≤ Fintype.card B →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (N : Matrix B B ℝ),
            FANRHO.IsFanMatrix cs χ ω N →
              spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2 →
                (∃ (a : B) (b : B) (c : B), FANTHM3.IsA3 M a b c) ∨
                  (∃ (a : B) (b : B) (c : B) (d : B), FANTHM3.IsA4 M a b c d) ∨
                    ∃ (a : B) (b : B) (c : B), FANTHM3.IsB3 M a b c
```

Definitions of the project: [`FANRHO.IsFanMatrix`](VERIFY-DEFINITIONS-2.md#def-fanrho-isfanmatrix), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANTHM3.IsB3`](VERIFY-DEFINITIONS-2.md#def-fanthm3-isb3), [`FANTHM3.IsA4`](VERIFY-DEFINITIONS-2.md#def-fanthm3-isa4), [`FANTHM3.IsA3`](VERIFY-DEFINITIONS-2.md#def-fanthm3-isa3), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

```text
'ClusterFan.Question_8_5_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `3 ≤ Fintype.card B`, `F74.IsFundamentalWeights M ω`, `FANRHO.IsFanMatrix cs χ ω N`, `spectralRadius ℂ (N.map ⇑(algebraMap ℝ ℂ)) < 2`.

The proof is in `Library/Steps/Fanb3h.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 7.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-7-2). Status: formal proof.

Note: the theorem takes the irreducible components of W_J as data (IsComps); Negative_simple_link_data says that they exist.

<a id="thm-clusterfan-theorem-8-6"></a>
**Lean theorem** `ClusterFan.Theorem_8_6` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_8_6 : FANLINKD.LINK

def FANLINKD.LINK : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (st : B → B),
              FANJOIN.IsStar cs st →
                (∀ v ∈ F16.verts (F16.cpf cs χ),
                    ∃ (t : ℤ) (i : B) (g : W),
                      FANPLACE.Pl χ (t, i) ∧
                        v =
                          FANJOIN.cl χ st (t, i)
                            (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω (t, i)))) ∧
                  ∀ (t : ℤ) (i : B) (g : W),
                    FANPLACE.Pl χ (t, i) →
                      ∀ (v : F16.CPFVtx B),
                        v =
                            FANJOIN.cl χ st (t, i)
                              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω (t, i))) →
                          ∀ (r : ℕ) (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B),
                            FANLINKD.IsComps χ i Q e →
                              v ∈ F16.verts (F16.cpf cs χ) ∧
                                FANLINKD.two v ∈ F74.Xi cs χ ω k ∧
                                  ∃ (y : W) (iota : (j : Fin r) → (Q j).G →* W),
                                    F18.IsParaPres cs χ {v} { r := r, Q := Q, y := y, e := e, iota := iota } ∧
                                      ∀ (ω' : (j : Fin r) → (Q j).B → (Q j).B →₀ ℝ)
                                        (k' : (j : Fin r) → ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))),
                                        FANLINKD.IsData Q ω' k' →
                                          ∃ (Ψ : FANLINKD.DVtx Q → F74.XiVtx B),
                                            FANLINKD.IsIso (FANLINKD.DJ Q ω' k')
                                                (F1.link (F74.Xi cs χ ω k) (FANLINKD.two v)) Ψ ∧
                                              (∀ x ∈ F16.verts (FANLINKD.DJ Q ω' k'),
                                                  (Ψ x).half = (ofLex x).snd.half) ∧
                                                ∀ (u : (j : Fin r) → (Q j).G),
                                                  ∀ x ∈ F16.verts (FANLINKD.DJ Q ω' k'),
                                                    Ψ (FANLINKD.dAct Q u x) =
                                                      L90SPH.xiAct cs
                                                        (F18.pelt { r := r, Q := Q, y := y, e := e, iota := iota } u)
                                                        (Ψ x)
```

Definitions of the project: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`FANLINKD.IsComps`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-iscomps), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F18.pelt`](VERIFY-DEFINITIONS-2.md#def-f18-pelt), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANLINKD.IsIso`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-isiso), [`FANLINKD.dAct`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dact), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`L90SPH.xiAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiact), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANLINKD.DJ`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dj), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F18.IsParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-isparapres), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`FANLINKD.two`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-two), [`FANLINKD.IsData`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-isdata), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANLINKD.DVtx`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dvtx).

```text
'ClusterFan.Theorem_8_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANJOIN.IsStar cs st`.

The proof is in `Library/Steps/Fanlinkd.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 7.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-7-3). Status: formal proof.

Note: the theorem takes the irreducible components of W_J as data (IsComps); Negative_simple_link_data says that they exist.

<a id="thm-clusterfan-corollary-8-7"></a>
**Lean theorem** `ClusterFan.Corollary_8_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_8_7 : FANLINKD.POLY

def FANLINKD.POLY : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    2 ≤ Fintype.card B →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsDecoration cs χ k →
              FANLINKD.IsPolytopal (F74.Xi cs χ ω k) →
                ∀ (i : B) (r : ℕ) (Q : Fin r → F18.CoxFactor) (e : (j : Fin r) → (Q j).B → B),
                  FANLINKD.IsComps χ i Q e →
                    ∀ (ω' : (j : Fin r) → (Q j).B → (Q j).B →₀ ℝ)
                      (k' : (j : Fin r) → ((Q j).B →₀ ℝ) → ZMod (2 * ((Q j).chi.order + 2))),
                      FANLINKD.IsData Q ω' k' →
                        FANLINKD.IsPolytopal (FANLINKD.DJ Q ω' k') ∧
                          ∀ (j : Fin r), FANLINKD.IsPolytopal (F74.Xi (Q j).cs (Q j).chi (ω' j) (k' j))
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`FANLINKD.IsComps`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-iscomps), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANLINKD.IsPolytopal`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-ispolytopal), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANLINKD.DJ`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dj), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FANLINKD.IsData`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-isdata), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANLINKD.DVtx`](VERIFY-DEFINITIONS-2.md#def-fanlinkd-dvtx).

```text
'ClusterFan.Corollary_8_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ Fintype.card B`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANLINKD.IsPolytopal (F74.Xi cs χ ω k)`, `FANLINKD.IsComps χ i Q e`, `FANLINKD.IsData Q ω' k'`.

The proof is in `Library/Steps/Fanlinkd.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 7.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-7-4). Status: formal proof.

<a id="thm-clusterfan-theorem-9-21"></a>
**Lean theorem** `ClusterFan.Theorem_9_21` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_21 : SYMPOLY.UNIT_SYMPOLY

def SYMPOLY.UNIT_SYMPOLY : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (X : Type) [inst_4 : AddCommGroup X] [inst_5 : _root_.Module ℝ X] [FiniteDimensional ℝ X],
              Module.finrank ℝ X = 2 * Fintype.card B →
                ∀ (φ : F74.XiVtx B → X) (P : Set X),
                  SYMPOLY.IsBoundaryIso (F74.Xi cs χ ω k) φ P →
                    ∀ (S : W → X →ᵃ[ℝ] X) (Z C : X →ᵃ[ℝ] X),
                      (∀ (w : W), SYMPOLY.ActsAs cs χ ω k φ (FANZETA.wmul cs w) ⇑(S w)) →
                        SYMPOLY.ActsAs cs χ ω k φ (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ FANZETA.zmul χ (FANZETA.zmul χ z))
                            ⇑Z →
                          SYMPOLY.ActsAs cs χ ω k φ FANZETA.conj ⇑C →
                            ∃ (Θ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] X),
                              (∀ (v : F74.XiVtx B),
                                  {v} ∈ F74.Xi cs χ ω k →
                                    ∃ (t : ℝ),
                                      0 < t ∧ φ v - SYMPOLY.bary (F74.Xi cs χ ω k) φ = t • Θ (F74.xiRay χ k v)) ∧
                                {K : Set X |
                                      ∃ (G : Set X),
                                        SYMPOLY.IsProperFace P G ∧
                                          K = SYMPOLY.coneOver (SYMPOLY.bary (F74.Xi cs χ ω k) φ) G} =
                                    {K : Set X | ∃ K' ∈ FANZETA.cones cs χ ω k, K = ⇑Θ '' K'} ∧
                                  (∀ c ∈ F74.Xi cs χ ω k,
                                      SYMPOLY.coneOver (SYMPOLY.bary (F74.Xi cs χ ω k) φ) ((convexHull ℝ) (φ '' ↑c)) =
                                        ⇑Θ '' F74.coneOf (F74.xiRay χ k) c) ∧
                                    (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)),
                                        (S w) (SYMPOLY.bary (F74.Xi cs χ ω k) φ + Θ z) =
                                          SYMPOLY.bary (F74.Xi cs χ ω k) φ + Θ (FANZETA.wmul cs w z)) ∧
                                      (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                                          Z (SYMPOLY.bary (F74.Xi cs χ ω k) φ + Θ z) =
                                            SYMPOLY.bary (F74.Xi cs χ ω k) φ +
                                              Θ (FANZETA.zmul χ (FANZETA.zmul χ z))) ∧
                                        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                                          C (SYMPOLY.bary (F74.Xi cs χ ω k) φ + Θ z) =
                                            SYMPOLY.bary (F74.Xi cs χ ω k) φ + Θ (FANZETA.conj z)
```

Definitions of the project: [`SYMPOLY.bary`](VERIFY-DEFINITIONS-3.md#def-sympoly-bary), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`SYMPOLY.IsBoundaryIso`](VERIFY-DEFINITIONS-3.md#def-sympoly-isboundaryiso), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`SYMPOLY.IsProperFace`](VERIFY-DEFINITIONS-3.md#def-sympoly-isproperface), [`FANZETA.wmul`](VERIFY-DEFINITIONS.md#def-fanzeta-wmul), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANZETA.zmul`](VERIFY-DEFINITIONS.md#def-fanzeta-zmul), [`SYMPOLY.ActsAs`](VERIFY-DEFINITIONS-3.md#def-sympoly-actsas), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SYMPOLY.coneOver`](VERIFY-DEFINITIONS-3.md#def-sympoly-coneover), [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FiniteDimensional ℝ X`, `Module.finrank ℝ X = 2 * Fintype.card B`, `SYMPOLY.IsBoundaryIso (F74.Xi cs χ ω k) φ P`, `∀ (w : W), SYMPOLY.ActsAs cs χ ω k φ (FANZETA.wmul cs w) ⇑(S w)`, `SYMPOLY.ActsAs cs χ ω k φ (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ FANZETA.zmul χ (FANZETA.zmul χ z)) ⇑Z`, `SYMPOLY.ActsAs cs χ ω k φ FANZETA.conj ⇑C`.

The proof is in `Library/Steps/Sympoly.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-1). Status: formal proof.

<a id="thm-clusterfan-lemma-10-4-a"></a>
**Lean theorem** `ClusterFan.Lemma_10_4_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_4_a : VIII10B.UNIT_VIII10B
```

This is the same proposition as in `ClusterFan.Lemma_10_1_c`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-c).

```text
'ClusterFan.Lemma_10_4_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Viii10b.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-4-b"></a>
**Lean theorem** `ClusterFan.Lemma_10_4_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_4_b : FLISO6.UNIT_FLISO6
```

This is the same proposition as in `ClusterFan.Lemma_10_1_d`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-d).

```text
'ClusterFan.Lemma_10_4_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso6.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-4-c"></a>
**Lean theorem** `ClusterFan.Lemma_10_4_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_4_c : FLISO3.UNIT_FLISO3
```

This is the same proposition as in `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

```text
'ClusterFan.Lemma_10_4_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso3.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 8.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-2). Status: formal proof.

- `ClusterFan.Theorem_10_5`: [entry 1.19](VERIFY.md#entry-1-19).

## Lemma 8.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-3). Status: formal proof.

Note: Mirror_lemma has the printed clauses only and assumes no cited theorem; Mirror_lemma_data says that the objects of the lemma exist. Lemma_10_6 is the form of the earlier version: it also has a clause that assumes the topological form of Theorem 9.4 of Bridgeland and Ruddat.

<a id="thm-clusterfan-mirror-lemma"></a>
**Lean theorem** `ClusterFan.Mirror_lemma` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Mirror_lemma (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ)
  (hω : F74.IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : F74.IsDecoration cs χ k)
  (P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ) (hP : VIII10C.IsPi cs χ k P) (A : CLCHART.TropAtlas)
  (s₀ : A.V) (e : B ≃ A.I s₀) (hA : VIII10C.Belongs χ A s₀ e) (θ : VIII10C.TT cs χ → A.X)
  (hθ : VIII10C.IsTheta cs χ A s₀ e θ) (z : CLCHART.VC cs) :
  [VIII10C.Mir1 cs z, VIII10C.Mir2 cs χ ↑(P z).1 ↑(P z).2, (θ (P z).1, θ (P z).2) ∉ A.S].TFAE
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10C.TT`](VERIFY-DEFINITIONS-3.md#def-viii10c-tt), [`VIII10C.IsPi`](VERIFY-DEFINITIONS-3.md#def-viii10c-ispi), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10C.Belongs`](VERIFY-DEFINITIONS-3.md#def-viii10c-belongs), [`VIII10C.IsTheta`](VERIFY-DEFINITIONS-3.md#def-viii10c-istheta), [`VIII10C.Mir1`](VERIFY-DEFINITIONS-3.md#def-viii10c-mir1), [`VIII10C.Mir2`](VERIFY-DEFINITIONS-3.md#def-viii10c-mir2).

```text
'ClusterFan.Mirror_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Mirrorsplit.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-mirror-lemma-data"></a>
**Lean theorem** `ClusterFan.Mirror_lemma_data` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Mirror_lemma_data (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ)
  (hω : F74.IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : F74.IsDecoration cs χ k) :
  (∃! P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ, VIII10C.IsPi cs χ k P) ∧
    (∀ (c b : B → B →₀ ℝ) (G : Matrix B B ℝ),
        FANCHAR.Lists χ c →
          FANCHAR.Lists χ b →
            FANCHAR.IsWindow χ c b G →
              ∀ (x : B → ℝ) (i : B), VIII10C.qC cs χ c (∑ j : B, fun₀ | b j => x j) i = ∑ j : B, G i j * x j) ∧
      (∃ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), VIII10C.Belongs χ A s₀ e) ∧
        ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
          VIII10C.Belongs χ A s₀ e →
            (∃! θ : VIII10C.TT cs χ → A.X, VIII10C.IsTheta cs χ A s₀ e θ) ∧
              ∀ (θ : VIII10C.TT cs χ → A.X), VIII10C.IsTheta cs χ A s₀ e θ → Function.Bijective θ
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10C.TT`](VERIFY-DEFINITIONS-3.md#def-viii10c-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`VIII10C.IsPi`](VERIFY-DEFINITIONS-3.md#def-viii10c-ispi), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`VIII10C.qC`](VERIFY-DEFINITIONS-3.md#def-viii10c-qc), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10C.Belongs`](VERIFY-DEFINITIONS-3.md#def-viii10c-belongs), [`VIII10C.IsTheta`](VERIFY-DEFINITIONS-3.md#def-viii10c-istheta).

```text
'ClusterFan.Mirror_lemma_data' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Mirrorsplit.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-6"></a>
**Lean theorem** `ClusterFan.Lemma_10_6` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_6 : VIII10C.UNIT_VIII10C

def VIII10C.UNIT_VIII10C : Prop :=
(∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsDecoration cs χ k →
              (∃! P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ, VIII10C.IsPi cs χ k P) ∧
                (∀ (c b : B → B →₀ ℝ) (G : Matrix B B ℝ),
                    FANCHAR.Lists χ c →
                      FANCHAR.Lists χ b →
                        FANCHAR.IsWindow χ c b G →
                          ∀ (x : B → ℝ) (i : B),
                            VIII10C.qC cs χ c (∑ j : B, fun₀ | b j => x j) i = ∑ j : B, G i j * x j) ∧
                  (∃ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), VIII10C.Belongs χ A s₀ e) ∧
                    (∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
                        VIII10C.Belongs χ A s₀ e →
                          (∃! θ : VIII10C.TT cs χ → A.X, VIII10C.IsTheta cs χ A s₀ e θ) ∧
                            ∀ (θ : VIII10C.TT cs χ → A.X), VIII10C.IsTheta cs χ A s₀ e θ → Function.Bijective θ) ∧
                      ∀ (P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ),
                        VIII10C.IsPi cs χ k P →
                          ∀ (z : CLCHART.VC cs),
                            (VIII10C.Mir1 cs z ↔ VIII10C.Mir2 cs χ ↑(P z).1 ↑(P z).2) ∧
                              ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
                                VIII10C.Belongs χ A s₀ e →
                                  ∀ (θ : VIII10C.TT cs χ → A.X),
                                    VIII10C.IsTheta cs χ A s₀ e θ →
                                      (VIII10C.Mir1 cs z ↔ (θ (P z).1, θ (P z).2) ∉ A.S)) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Finite W]
      (cs : CoxeterSystem M W),
      F16.IsIrreducible M →
        (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
          ∀ [inst_2 : Quiver B] [inst_3 : (i j : B) → Fintype (i ⟶ j)],
            VIII10C.IsOrient M →
              ∀ (χ : F16.Bicolouring cs) (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
                (∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)) →
                  ∃ (t : A.V) (f : B ≃ A.I t), VIII10C.Belongs χ A t f) ∧
    (VIII10C.BridgelandRuddat94 →
      ∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
        [inst_3 : Finite W] (cs : CoxeterSystem M W),
        F16.IsIrreducible M →
          (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
            ∀ [inst_4 : Quiver B] [inst_5 : (i j : B) → Fintype (i ⟶ j)],
              VIII10C.IsOrient M → Nonempty (VIII10C.DG.StabBr B ≃ₜ MulAction.orbitRel.Quotient W ↑(CLCHART.Reg cs)))
```

Definitions of the project: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII10C.DG.KProj`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-kproj), [`VIII10C.Mir1`](VERIFY-DEFINITIONS-3.md#def-viii10c-mir1), [`VIII10C.Mir2`](VERIFY-DEFINITIONS-3.md#def-viii10c-mir2), [`TauCeti.CurvedDGRightModuleCat.homotopyPretriangulated`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homotopypretriangulated), [`VIII10C.DG.FinCoh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-fincoh), [`TauCeti.ginzburgThreeDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedifferential), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII10C.CatStab.Br`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-br), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`TauCeti.DGHomotopyCategory.instLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instlinear), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`CLSTAB.Trop`](VERIFY-DEFINITIONS-2.md#def-clstab-trop), [`VIII10C.TT`](VERIFY-DEFINITIONS-3.md#def-viii10c-tt), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`VIII10C.DG.DQ`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-dq), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`VIII10C.DG.IsSimpleAt`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-issimpleat), [`VIII10C.qC`](VERIFY-DEFINITIONS-3.md#def-viii10c-qc), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`VIII10C.IsTheta`](VERIFY-DEFINITIONS-3.md#def-viii10c-istheta), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`VIII10C.DG.StabBr`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-stabbr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby-gradedalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`VIII10C.BridgelandRuddat94`](VERIFY-DEFINITIONS-3.md#def-viii10c-bridgelandruddat94), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10C.IsPi`](VERIFY-DEFINITIONS-3.md#def-viii10c-ispi), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`VIII10C.IsOrient`](VERIFY-DEFINITIONS-3.md#def-viii10c-isorient), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite), [`VIII10C.Belongs`](VERIFY-DEFINITIONS-3.md#def-viii10c-belongs), [`VIII10C.CatStab.instTopologicalSpaceCond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-insttopologicalspacecond), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`VIII10C.quivM`](VERIFY-DEFINITIONS-3.md#def-viii10c-quivm), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_10_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- One clause, which the printed lemma does not have, assumes `VIII10C.BridgelandRuddat94` (T. Bridgeland and H. Ruddat, arXiv:2505.03433, Theorem 9.4, for homeomorphisms). The other clauses assume no published theorem.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii10c.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 8.4 (stabilizers)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-4). Status: formal proof.

Note: Lean writes the largest number as an upper bound for all clusters and a cluster with equality, and the rank of the stabilizer as the codimension of its fixed space.

<a id="thm-clusterfan-stabilizer-rank"></a>
**Lean theorem** `ClusterFan.Stabilizer_rank` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Stabilizer_rank : QRANK.UNIT_QRANK

def QRANK.UNIT_QRANK : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∃! P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ, VIII10C.IsPi cs χ k P) ∧
              (∀ (c : B → B →₀ ℝ),
                  FANCHAR.Lists χ c →
                    ∃ (R : B → B →₀ ℝ),
                      CLJUMP.IsDual χ c R ∧ ∀ (i : B), ∃ (t : W), cs.IsReflection t ∧ CLSTAB.IsRefl cs t (R i)) ∧
                ∀ (P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ),
                  VIII10C.IsPi cs χ k P →
                    (∀ (z : CLCHART.VC cs),
                        (∃ (g : W) (J : Finset B),
                            MulAction.stabilizer W z = QRANK.cnj g (F16.parabolic cs ↑J) ∧
                              QRANK.srk cs (MulAction.stabilizer W z) = J.card) ∧
                          (∀ (c : B → B →₀ ℝ),
                              QRANK.Over cs χ c ↑(P z).2 →
                                (QRANK.zer cs χ c ↑(P z).1 ↑(P z).2).card ≤ QRANK.srk cs (MulAction.stabilizer W z)) ∧
                            (∃ (c : B → B →₀ ℝ),
                                QRANK.Over cs χ c ↑(P z).2 ∧
                                  (QRANK.zer cs χ c ↑(P z).1 ↑(P z).2).card =
                                    QRANK.srk cs (MulAction.stabilizer W z)) ∧
                              (∀ (δ : ℝ),
                                  0 < δ → ∃! η : VIII10C.TT cs χ, QRANK.IsPert cs χ (↑(P z).1) (↑(P z).2) δ η) ∧
                                (∃ (δ₀ : ℝ),
                                    0 < δ₀ ∧
                                      ∀ (δ : ℝ),
                                        0 < δ →
                                          δ < δ₀ →
                                            ∀ (η : VIII10C.TT cs χ),
                                              QRANK.IsPert cs χ (↑(P z).1) (↑(P z).2) δ η →
                                                (↑(P z).2).support ⊆ (↑η).support ∧
                                                  QRANK.srk cs (MulAction.stabilizer W z) + (↑η).support.card =
                                                      Fintype.card B ∧
                                                    ∀ (c : B → B →₀ ℝ),
                                                      QRANK.Over cs χ c ↑η →
                                                        (QRANK.zer cs χ c ↑(P z).1 ↑(P z).2).card =
                                                          QRANK.srk cs (MulAction.stabilizer W z)) ∧
                                  ∀ (c R : B → B →₀ ℝ),
                                    QRANK.Over cs χ c ↑(P z).2 →
                                      CLJUMP.IsDual χ c R →
                                        (QRANK.zer cs χ c ↑(P z).1 ↑(P z).2).card =
                                            QRANK.srk cs (MulAction.stabilizer W z) →
                                          ∃ (g : W),
                                            MulAction.stabilizer W z =
                                              QRANK.cnj g (QRANK.rgen cs R (QRANK.zer cs χ c ↑(P z).1 ↑(P z).2))) ∧
                      ∀ (z z' : CLCHART.VC cs),
                        (↑(P z).1).support = (↑(P z').1).support →
                          (↑(P z).2).support = (↑(P z').2).support →
                            (∀ (c : B → B →₀ ℝ),
                                FANCHAR.Lists χ c →
                                  QRANK.zer cs χ c ↑(P z).1 ↑(P z).2 = QRANK.zer cs χ c ↑(P z').1 ↑(P z').2) ∧
                              QRANK.srk cs (MulAction.stabilizer W z) = QRANK.srk cs (MulAction.stabilizer W z') ∧
                                ∃ (g : W), MulAction.stabilizer W z' = QRANK.cnj g (MulAction.stabilizer W z)
```

Definitions of the project: [`F16.parabolic`](VERIFY-DEFINITIONS-2.md#def-f16-parabolic), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`QRANK.IsPert`](VERIFY-DEFINITIONS-3.md#def-qrank-ispert), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLSTAB.Trop`](VERIFY-DEFINITIONS-2.md#def-clstab-trop), [`VIII10C.TT`](VERIFY-DEFINITIONS-3.md#def-viii10c-tt), [`CLSTAB.IsRefl`](VERIFY-DEFINITIONS-2.md#def-clstab-isrefl), [`QRANK.cnj`](VERIFY-DEFINITIONS-3.md#def-qrank-cnj), [`QRANK.srk`](VERIFY-DEFINITIONS-3.md#def-qrank-srk), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10C.IsPi`](VERIFY-DEFINITIONS-3.md#def-viii10c-ispi), [`QRANK.zer`](VERIFY-DEFINITIONS-3.md#def-qrank-zer), [`QRANK.Over`](VERIFY-DEFINITIONS-3.md#def-qrank-over), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc), [`QRANK.rgen`](VERIFY-DEFINITIONS-3.md#def-qrank-rgen), [`CLJUMP.IsDual`](VERIFY-DEFINITIONS-2.md#def-cljump-isdual), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Stabilizer_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Qrank.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 8.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-5). Status: formal proof.

<a id="thm-clusterfan-proposition-10-7"></a>
**Lean theorem** `ClusterFan.Proposition_10_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_10_7 : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Proposition_10_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-6). Status: formal proof.

Note: part (5): Proposition_10_10_a and Proposition_10_10_b.

<a id="thm-clusterfan-lemma-10-8-a"></a>
**Lean theorem** `ClusterFan.Lemma_10_8_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_8_a : FLISO3.UNIT_FLISO3
```

This is the same proposition as in `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

```text
'ClusterFan.Lemma_10_8_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-8-b"></a>
**Lean theorem** `ClusterFan.Lemma_10_8_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_8_b : CLHALF.UNIT_CLHALF

def CLHALF.UNIT_CLHALF : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      ∃ (T : ↑(VIII10A.TT χ) ≃ₜ ↑(VIII10A.TT χ)) (J :
        ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ) ≃ₜ ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
        (∀ (φ : ↑(VIII10A.TT χ)) (b : VIII10A.Lbl cs), ↑(T φ) b = ↑φ (CLHALF.up χ b)) ∧
          (∀ (x y : ↑(VIII10A.TT χ)), J (x, y) = (T y, x)) ∧
            (CLHALF.CS χ).Nonempty ∧
              (∀ (c : B → B →₀ ℝ),
                  FANCHAR.Lists χ c →
                    VIII10A.IsG χ c (VIII10A.GG cs χ c) ∧
                      (∀ (G : B → VIII10A.Lbl cs → ℝ), VIII10A.IsG χ c G → G = VIII10A.GG cs χ c) ∧
                        VIII10A.IsG (QGFan.op χ) c (VIII10A.GG cs (QGFan.op χ) c)) ∧
                (∀ (φ : ↑(VIII10A.TT χ)), CLHALF.q χ CLCHART.O ↑(T φ) = CLHALF.That χ (CLHALF.q χ CLCHART.O ↑φ)) ∧
                  (∀ (ω : B → B →₀ ℝ),
                      F74.IsFundamentalWeights M ω →
                        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                          F74.IsDecoration cs χ k →
                            ∀ (p : CLCHART.VC cs → (B → ℝ) × (B → ℝ)),
                              CLCHART.IsForget cs χ k p →
                                (∀ (e : CLCHART.VC cs),
                                    p (CLHALF.zc cs (-(Real.pi / (↑χ.order + 2))) e) =
                                      (CLHALF.That χ (p e).2, (p e).1)) ∧
                                  (∃ (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
                                      ∀ (e : CLCHART.VC cs),
                                        p e = (CLHALF.q χ CLCHART.O ↑(P e).1, CLHALF.q χ CLCHART.O ↑(P e).2)) ∧
                                    ∀ (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
                                      (∀ (e : CLCHART.VC cs),
                                          p e = (CLHALF.q χ CLCHART.O ↑(P e).1, CLHALF.q χ CLCHART.O ↑(P e).2)) →
                                        ∀ (e : CLCHART.VC cs),
                                          P (CLHALF.zc cs (-(Real.pi / (↑χ.order + 2))) e) = J (P e)) ∧
                    ((∀ (z : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)), z ∈ CLHALF.CS χ ↔ J z ∈ CLHALF.CS χ) ∧
                        (∀ (n : ℕ),
                            J.toEquiv ^ n = 1 ↔
                              ∃ (g : W),
                                ∀ (e : CLCHART.VC cs), g • e = CLHALF.zc cs (↑n * (Real.pi / (↑χ.order + 2))) e) ∧
                          ((∃ (g : W), ∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) g) v = -v) →
                              orderOf J.toEquiv = χ.order + 2) ∧
                            ((¬∃ (g : W), ∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) g) v = -v) →
                              orderOf J.toEquiv = 2 * (χ.order + 2))) ∧
                      (∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c),
                          (∀ (b : VIII10A.Lbl cs) (j : B),
                              CLHALF.up χ b = CLHALF.lab hc j →
                                ∀ (i : B), CLSTAB.col cs χ c (↑b) i = if i = j then -1 else 0) ∧
                            ∀ (φ : ↑(VIII10A.TT χ)),
                              ↑φ ∈ VIII10A.TTD χ c → ∀ (i : B), CLHALF.q χ c (↑(T φ)) i = -↑φ (CLHALF.lab hc i)) ∧
                        (∀ (a d : B → B →₀ ℝ),
                            FANCHAR.Lists χ a →
                              FANCHAR.Lists χ d →
                                IsUnit (CLHALF.Gm cs χ a d) ∧
                                  ∀ (φ : ↑(VIII10A.TT χ)) (y v : B → ℝ),
                                    (∀ (i : B), 0 ≤ y i) →
                                      (∀ (i : B), 0 ≤ v i) →
                                        CLHALF.q χ a ↑φ = (CLHALF.Gm cs χ a d).mulVec y - v →
                                          (CLHALF.Gm cs χ a d).mulVec (CLHALF.q χ d ↑φ) = CLHALF.q χ a ↑φ) ∧
                          ((∀ (x y : ↑(VIII10A.TT χ)),
                                (x, y) ∈ CLHALF.CS χ ↔
                                  (CLHALF.q χ CLCHART.O ↑x, CLHALF.q χ CLCHART.O ↑y) ∈ CLCHART.S (CLCHART.v0 χ)) ∧
                              CLHALF.CS χ = ⋃ (α : CLHALF.Idx χ), CLHALF.Ut χ α ∧
                                (∀ (α : CLHALF.Idx χ), IsOpen (CLHALF.Ut χ α) ∧ IsHomeomorph (CLHALF.wm χ α)) ∧
                                  (∀ (α : CLHALF.Idx χ),
                                      ∀ z ∈ CLHALF.Ut χ α,
                                        ∀ (d : B → B →₀ ℝ),
                                          FANCHAR.Lists χ d →
                                            ↑z.2 ∈ VIII10A.TTD χ d →
                                              CLHALF.cx (CLHALF.q χ d ↑z.1) (CLHALF.q χ d ↑z.2) =
                                                ((CLHALF.Gm cs χ d ↑α.1).map Complex.ofReal).mulVec
                                                  (CLHALF.wm χ α z)) ∧
                                    ∀ (α α' : CLHALF.Idx χ),
                                      ∀ z ∈ CLHALF.Ut χ α,
                                        z ∈ CLHALF.Ut χ α' →
                                          ∃ (N : Matrix B B ℝ),
                                            IsUnit N ∧
                                              ∀ᶠ (z' : ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)) in nhds z,
                                                CLHALF.wm χ α z' =
                                                  (N.map Complex.ofReal).mulVec (CLHALF.wm χ α' z')) ∧
                            ∃ (act : ℂ → ↑(CLHALF.CS χ) → ↑(CLHALF.CS χ)),
                              CLHALF.IsFlow (CLHALF.Ut χ) (CLHALF.wm χ) (CLHALF.CS χ) act ∧
                                (∀ (act' : ℂ → ↑(CLHALF.CS χ) → ↑(CLHALF.CS χ)),
                                    CLHALF.IsFlow (CLHALF.Ut χ) (CLHALF.wm χ) (CLHALF.CS χ) act' → act' = act) ∧
                                  (∀ (s : ℂ) (α α' : CLHALF.Idx χ) (z : ↑(CLHALF.CS χ)),
                                      ↑z ∈ CLHALF.Ut χ α →
                                        ↑(act s z) ∈ CLHALF.Ut χ α' →
                                          ∃ (L : (B → ℂ) ≃ₗ[ℂ] B → ℂ),
                                            ∀ᶠ (z' : ↑(CLHALF.CS χ)) in nhds z,
                                              CLHALF.wm χ α' ↑(act s z') = L (CLHALF.wm χ α ↑z')) ∧
                                    (∀ (z : ↑(CLHALF.CS χ)) (a : B → B →₀ ℝ),
                                        FANCHAR.Lists χ a →
                                          (∀ (i : B),
                                              ↑(CLHALF.q χ a (↑(↑z).1) i) + ↑(CLHALF.q χ a (↑(↑z).2) i) * Complex.I ∈
                                                CLCHART.Hhalf) →
                                            ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
                                              CLHALF.cx (CLHALF.q χ a ↑(↑(act (↑θ * Complex.I) z)).1)
                                                  (CLHALF.q χ a ↑(↑(act (↑θ * Complex.I) z)).2) =
                                                Complex.exp (↑θ * Complex.I) •
                                                  CLHALF.cx (CLHALF.q χ a ↑(↑z).1) (CLHALF.q χ a ↑(↑z).2)) ∧
                                      (∀ (z : ↑(CLHALF.CS χ)),
                                          ↑(act (↑Real.pi / 2 * Complex.I) z) = (T (↑z).2, (↑z).1)) ∧
                                        (∀ (z : ↑(CLHALF.CS χ)),
                                            ↑(act (↑Real.pi * Complex.I) z) = (T (↑z).1, T (↑z).2)) ∧
                                          ∀ (ω : B → B →₀ ℝ),
                                            F74.IsFundamentalWeights M ω →
                                              ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                                                F74.IsDecoration cs χ k →
                                                  ∀ (p : CLCHART.VC cs → (B → ℝ) × (B → ℝ)),
                                                    CLCHART.IsForget cs χ k p →
                                                      ∀ (P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)),
                                                        (∀ (e : CLCHART.VC cs),
                                                            p e =
                                                              (CLHALF.q χ CLCHART.O ↑(P e).1,
                                                                CLHALF.q χ CLCHART.O ↑(P e).2)) →
                                                          (∀ (e : CLCHART.VC cs),
                                                              P e ∈ CLHALF.CS χ ↔ e ∈ CLCHART.Reg cs) ∧
                                                            (∀ (e : CLCHART.VC cs) (h : P e ∈ CLHALF.CS χ),
                                                                P (CLHALF.zc cs (-(Real.pi / (↑χ.order + 2))) e) =
                                                                  ↑(act (↑Real.pi / 2 * Complex.I) ⟨P e, h⟩)) ∧
                                                              ∀ (e : CLCHART.VC cs)
                                                                (h : P (CLHALF.cj cs e) ∈ CLHALF.CS χ),
                                                                P
                                                                    (CLHALF.cj cs
                                                                      (CLHALF.zc cs (Real.pi / (↑χ.order + 2)) e)) =
                                                                  ↑(act (↑Real.pi / 2 * Complex.I)
                                                                      ⟨P (CLHALF.cj cs e), h⟩)
```

Definitions of the project: [`CLHALF.zc`](VERIFY-DEFINITIONS-2.md#def-clhalf-zc), [`CLHALF.q`](VERIFY-DEFINITIONS.md#def-clhalf-q), [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII10A.GG`](VERIFY-DEFINITIONS.md#def-viii10a-gg), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`CLHALF.Ut`](VERIFY-DEFINITIONS.md#def-clhalf-ut), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`CLHALF.cj`](VERIFY-DEFINITIONS-2.md#def-clhalf-cj), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLCHART.Hhalf`](VERIFY-DEFINITIONS.md#def-clchart-hhalf), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`CLHALF.That`](VERIFY-DEFINITIONS-2.md#def-clhalf-that), [`QGFan.op`](VERIFY-DEFINITIONS.md#def-qgfan-op), [`CLSTAB.col`](VERIFY-DEFINITIONS.md#def-clstab-col), [`CLCHART.S`](VERIFY-DEFINITIONS-2.md#def-clchart-s), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLHALF.cx`](VERIFY-DEFINITIONS.md#def-clhalf-cx), [`CLHALF.up`](VERIFY-DEFINITIONS-2.md#def-clhalf-up), [`CLHALF.IsFlow`](VERIFY-DEFINITIONS-2.md#def-clhalf-isflow), [`CLCHART.IsForget`](VERIFY-DEFINITIONS-2.md#def-clchart-isforget), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLHALF.Gm`](VERIFY-DEFINITIONS.md#def-clhalf-gm), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLCHART.O`](VERIFY-DEFINITIONS.md#def-clchart-o), [`VIII10A.TTD`](VERIFY-DEFINITIONS-3.md#def-viii10a-ttd), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_10_8_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Clhalf.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-10-10-a"></a>
**Lean theorem** `ClusterFan.Proposition_10_10_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_10_10_a : FLISO3.UNIT_FLISO3
```

This is the same proposition as in `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

```text
'ClusterFan.Proposition_10_10_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-10-10-b"></a>
**Lean theorem** `ClusterFan.Proposition_10_10_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_10_10_b : BRCHART.UNIT_BRCHART
```

This is the same proposition as in `ClusterFan.Theorem_10_9_e`: [entry 1.24](VERIFY.md#entry-1-24).

```text
'ClusterFan.Proposition_10_10_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 8.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-7). Status: formal proof.

- `ClusterFan.Theorem_10_9_a`: [entry 1.20](VERIFY.md#entry-1-20).

- `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

- `ClusterFan.Theorem_10_9_c`: [entry 1.22](VERIFY.md#entry-1-22).

- `ClusterFan.Theorem_10_9_d`: [entry 1.23](VERIFY.md#entry-1-23).

- `ClusterFan.Theorem_10_9_e`: [entry 1.24](VERIFY.md#entry-1-24).

Note on the last theorem: Theorem_10_9_b is the whole theorem, with another proof than the printed one and without a cited hypothesis. Complex_structure_printed has the same conclusion and the steps of the printed proof, with two differences; its hypothesis is the used part of Proposition A.13 of W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (doi 10.5281/zenodo.25704630), at the level 1. Lemma A.10 of that paper is not assumed.

<a id="thm-clusterfan-complex-structure-printed"></a>
**Lean theorem** `ClusterFan.Complex_structure_printed` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Complex_structure_printed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hA : PERIODCITE.FullPeriod cs χ 1) :
  FLISO3.S_hol cs hM χ
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`PERIODCITE.FullPeriod`](VERIFY-DEFINITIONS-7.md#def-periodcite-fullperiod), [`FLISO3.S_hol`](VERIFY-DEFINITIONS.md#def-fliso3-s-hol).

```text
'ClusterFan.Complex_structure_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorem taken as a hypothesis: `PERIODCITE.FullPeriod cs χ 1`, the used clauses of Proposition A.13 of W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (doi 10.5281/zenodo.25704630), at the level `1`.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Periodcite.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 8.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-8). Status: formal proof with one cited hypothesis.

Note: hypothesis: Theorem 9.4 of Bridgeland and Ruddat, named BRCHART.BridgelandRuddat94For.

<a id="thm-clusterfan-corollary-10-11-a"></a>
**Lean theorem** `ClusterFan.Corollary_10_11_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_10_11_a.{u_1, u_2} : BRCHART.UNIT_STAB

def BRCHART.UNIT_STAB : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
      ∀ [inst_4 : Quiver B] [inst_5 : (i j : B) → Fintype (i ⟶ j)],
        VIII10C.IsOrient M →
          ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
            (∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)) →
              ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
                BRCHART.IsAtlas A c →
                  ∀ (E : Type u) (H : Type v) [inst_6 : NormedAddCommGroup E] [inst_7 : NormedSpace ℂ E]
                    [inst_8 : TopologicalSpace H] (J : ModelWithCorners ℂ E H)
                    [inst_9 : ChartedSpace H (VIII10C.DG.StabBr B)],
                    BRCHART.BridgelandRuddat94For A c J (VIII10C.DG.StabBr B) →
                      Nonempty
                        (Diffeomorph J (modelWithCornersSelf ℂ (B → ℂ)) (VIII10C.DG.StabBr B) (CLFOLDOPP.Orb cs) ⊤)
```

Definitions of the project: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII10C.DG.KProj`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-kproj), [`TauCeti.CurvedDGRightModuleCat.homotopyPretriangulated`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homotopypretriangulated), [`VIII10C.DG.FinCoh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-fincoh), [`TauCeti.ginzburgThreeDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedifferential), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`VIII10C.CatStab.Br`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-br), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`TauCeti.DGHomotopyCategory.instLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instlinear), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`BRCHART.IsAtlas`](VERIFY-DEFINITIONS.md#def-brchart-isatlas), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`VIII10C.DG.DQ`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-dq), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`VIII10C.DG.IsSimpleAt`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-issimpleat), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`VIII10C.DG.StabBr`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-stabbr), [`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby-gradedalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`BRCHART.BridgelandRuddat94For`](VERIFY-DEFINITIONS-2.md#def-brchart-bridgelandruddat94for), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`VIII10C.IsOrient`](VERIFY-DEFINITIONS-3.md#def-viii10c-isorient), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite), [`VIII10C.CatStab.instTopologicalSpaceCond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-insttopologicalspacecond), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`VIII10C.quivM`](VERIFY-DEFINITIONS-3.md#def-viii10c-quivm).

```text
'ClusterFan.Corollary_10_11_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `BRCHART.BridgelandRuddat94For`. Source: T. Bridgeland and H. Ruddat, arXiv:2505.03433, Theorem 9.4.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3`, `VIII10C.IsOrient M`, `∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)`, `BRCHART.IsAtlas A c`, `BRCHART.BridgelandRuddat94For A c J (VIII10C.DG.StabBr B)`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-10-11-b"></a>
**Lean theorem** `ClusterFan.Corollary_10_11_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_10_11_b : BRCHART.UNIT_ADE

def BRCHART.UNIT_ADE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
      ∀ [inst_4 : Quiver B] [inst_5 : (i j : B) → Fintype (i ⟶ j)],
        VIII10C.IsOrient M →
          ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
            (∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)) →
              (∃ (c : ChartedSpace (B → ℂ) ↑A.S), BRCHART.IsAtlas A c) ∧
                ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
                  BRCHART.IsAtlas A c →
                    IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑A.S ∧
                      Nonempty
                        (Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ))
                          (CLFOLDOPP.Orb cs) ↑A.S ⊤)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`BRCHART.IsAtlas`](VERIFY-DEFINITIONS.md#def-brchart-isatlas), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10C.IsOrient`](VERIFY-DEFINITIONS-3.md#def-viii10c-isorient), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`VIII10C.quivM`](VERIFY-DEFINITIONS-3.md#def-viii10c-quivm).

```text
'ClusterFan.Corollary_10_11_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3`, `VIII10C.IsOrient M`, `∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-10-11-c"></a>
**Lean theorem** `ClusterFan.Corollary_10_11_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_10_11_c : BRCHART.UNIT_ADE_SIGN

def BRCHART.UNIT_ADE_SIGN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
      ∀ [inst_4 : Quiver B] [inst_5 : (i j : B) → Fintype (i ⟶ j)],
        VIII10C.IsOrient M →
          ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
            (∀ (i j : B), A.v s₀ (e i) (e j) = -↑(VIII10C.quivM B i j)) →
              (∃ (c : ChartedSpace (B → ℂ) ↑A.S), BRCHART.IsAtlas A c) ∧
                ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
                  BRCHART.IsAtlas A c →
                    IsManifold (modelWithCornersSelf ℂ (B → ℂ)) ⊤ ↑A.S ∧
                      Nonempty
                        (Diffeomorph (modelWithCornersSelf ℂ (B → ℂ)) (modelWithCornersSelf ℂ (B → ℂ))
                          (CLFOLDOPP.Orb cs) ↑A.S ⊤)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`BRCHART.IsAtlas`](VERIFY-DEFINITIONS.md#def-brchart-isatlas), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10C.IsOrient`](VERIFY-DEFINITIONS-3.md#def-viii10c-isorient), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`VIII10C.quivM`](VERIFY-DEFINITIONS-3.md#def-viii10c-quivm).

```text
'ClusterFan.Corollary_10_11_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3`, `VIII10C.IsOrient M`, `∀ (i j : B), A.v s₀ (e i) (e j) = -↑(VIII10C.quivM B i j)`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

## Remark 8.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-8-9). Status: formal proof.

Note: the step that the remark adds has no hypothesis; Remark_10_12_b and Remark_10_12_c state Corollary 8.8 with its named hypothesis; the sentences on the printed proof of the cited theorem have no Lean theorem.

<a id="thm-clusterfan-remark-10-12-a"></a>
**Lean theorem** `ClusterFan.Remark_10_12_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_10_12_a : FLISO6.UNIT_FLISO6
```

This is the same proposition as in `ClusterFan.Lemma_10_1_d`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-d).

```text
'ClusterFan.Remark_10_12_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso6.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-10-12-b"></a>
**Lean theorem** `ClusterFan.Remark_10_12_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_10_12_b.{u_1, u_2} : BRCHART.UNIT_STAB
```

This is the same proposition as in `ClusterFan.Corollary_10_11_a`: [statement](#thm-clusterfan-corollary-10-11-a).

```text
'ClusterFan.Remark_10_12_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `BRCHART.BridgelandRuddat94For`. Source: T. Bridgeland and H. Ruddat, arXiv:2505.03433, Theorem 9.4.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3`, `VIII10C.IsOrient M`, `∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)`, `BRCHART.IsAtlas A c`, `BRCHART.BridgelandRuddat94For A c J (VIII10C.DG.StabBr B)`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-10-12-c"></a>
**Lean theorem** `ClusterFan.Remark_10_12_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_10_12_c.{u_1, u_2, u_3} : BRCHART.UNIT_COR

def BRCHART.UNIT_COR : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
      ∀ [inst_4 : Quiver B] [inst_5 : (i j : B) → Fintype (i ⟶ j)],
        VIII10C.IsOrient M →
          ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
            (∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)) →
              ∀ (c : ChartedSpace (B → ℂ) ↑A.S),
                BRCHART.IsAtlas A c →
                  ∀ (E : Type u) (H : Type v) [inst_6 : NormedAddCommGroup E] [inst_7 : NormedSpace ℂ E]
                    [inst_8 : TopologicalSpace H] (J : ModelWithCorners ℂ E H) (X : Type w)
                    [inst_9 : TopologicalSpace X] [inst_10 : ChartedSpace H X],
                    BRCHART.BridgelandRuddat94For A c J X →
                      Nonempty (Diffeomorph J (modelWithCornersSelf ℂ (B → ℂ)) X (CLFOLDOPP.Orb cs) ⊤)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLMFD.instChartedSpaceForallComplexElemVCReg`](VERIFY-DEFINITIONS.md#def-clmfd-instchartedspaceforallcomplexelemvcreg), [`BRCHART.IsAtlas`](VERIFY-DEFINITIONS.md#def-brchart-isatlas), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`BRCHART.BridgelandRuddat94For`](VERIFY-DEFINITIONS-2.md#def-brchart-bridgelandruddat94for), [`VIII10C.IsOrient`](VERIFY-DEFINITIONS-3.md#def-viii10c-isorient), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg), [`VIII10C.quivM`](VERIFY-DEFINITIONS-3.md#def-viii10c-quivm).

```text
'ClusterFan.Remark_10_12_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `BRCHART.BridgelandRuddat94For`. Source: T. Bridgeland and H. Ruddat, arXiv:2505.03433, Theorem 9.4.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3`, `VIII10C.IsOrient M`, `∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)`, `BRCHART.IsAtlas A c`, `BRCHART.BridgelandRuddat94For A c J X`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-10-12-d"></a>
**Lean theorem** `ClusterFan.Remark_10_12_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_10_12_d : FLISO3.UNIT_FLISO3
```

This is the same proposition as in `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

```text
'ClusterFan.Remark_10_12_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-10-12-e"></a>
**Lean theorem** `ClusterFan.Remark_10_12_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_10_12_e : BRCHART.UNIT_BRCHART
```

This is the same proposition as in `ClusterFan.Theorem_10_9_e`: [entry 1.24](VERIFY.md#entry-1-24).

```text
'ClusterFan.Remark_10_12_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i j : B), A.v s₀ (o₀ i) (o₀ j) = CLCHART.v0 χ i j`.

The proof is in `Library/Steps/Brchart.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-1). Status: formal proof.

<a id="thm-clusterfan-lemma-vi-29"></a>
**Lean theorem** `ClusterFan.Lemma_VI_29` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_VI_29 : FLISO8.UNIT_FLISO8

def FLISO8.UNIT_FLISO8 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
  (F16.IsIrreducible M → FLHALF8.HalfAll cs χ ∧ FLTWIST8.TwistAll cs χ ∧ FLISO8.MirrorAll cs χ) ∧
    (Fintype.card B = 1 → FLISO8.RankOneAll cs χ)
```

Definitions of the project: [`FLISO8.RankOneAll`](VERIFY-DEFINITIONS-2.md#def-fliso8-rankoneall), [`FLISO8.MirrorAll`](VERIFY-DEFINITIONS-2.md#def-fliso8-mirrorall), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FLHALF8.HalfAll`](VERIFY-DEFINITIONS-2.md#def-flhalf8-halfall), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLTWIST8.TwistAll`](VERIFY-DEFINITIONS-2.md#def-fltwist8-twistall).

```text
'ClusterFan.Lemma_VI_29' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

The proof is in `Library/Steps/Fliso8.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-2). Status: formal proof.

<a id="thm-clusterfan-lemma-vi-36"></a>
**Lean theorem** `ClusterFan.Lemma_VI_36` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_VI_36 : FLISO6.UNIT_FLISO6
```

This is the same proposition as in `ClusterFan.Lemma_10_1_d`: [statement](VERIFY-FAN.md#thm-clusterfan-lemma-10-1-d).

```text
'ClusterFan.Lemma_VI_36' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso6.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-3). Status: formal proof.

<a id="thm-clusterfan-lemma-vi-37"></a>
**Lean theorem** `ClusterFan.Lemma_VI_37` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_VI_37 : FLISO3.UNIT_FLISO3
```

This is the same proposition as in `ClusterFan.Theorem_10_9_b`: [entry 1.21](VERIFY.md#entry-1-21).

```text
'ClusterFan.Lemma_VI_37' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso3.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-4). Status: formal proof.

Note: Flat_chart_compare. The map Pi, the flat charts and the sets U(C, A) are defined as in Appendix B; the existence and the uniqueness of the flat chart are proved in the same file, so Lemma A.10 of the paper on Milnor fibres is not assumed.

<a id="thm-clusterfan-flat-chart-compare"></a>
**Lean theorem** `ClusterFan.Flat_chart_compare` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Flat_chart_compare {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (hM : F16.IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
  (hk : F74.IsDecoration cs χ k) {P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)} (hP : JOIN68.IsPi cs χ k P)
  {z₀ : CLCHART.VC cs} (h0 : z₀ ∈ CLCHART.Reg cs) :
  (∃ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c),
      (∀ (v : VIII10A.Lbl cs), ↑(P z₀).2 v ≠ 0 → ∃ (i : B), c i = ↑v) ∧
        P z₀ ∈ FLISO3.UA χ hc {i : B | ↑(P z₀).2 (CLHALF.lab hc i) ≠ 0} ∧ ∃ (g : W), z₀ ∈ APPB.St cs χ k c g) ∧
    ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B) (g : W),
      P z₀ ∈ FLISO3.UA χ hc β →
        z₀ ∈ APPB.St cs χ k c g →
          (∃ (Q : CLCHART.VC cs → B → ℂ), APPB.IsFlatChart k P z₀ hc g Q) ∧
            ∀ (Q : CLCHART.VC cs → B → ℂ),
              APPB.IsFlatChart k P z₀ hc g Q →
                ∀ (K : B → VIII10A.Lbl cs → ℝ),
                  FLISO3.IsK χ c K →
                    ∀ᶠ (z : CLCHART.VC cs) in nhds z₀,
                      ∀ (i : B), Q z i = Complex.I * (starRingEnd ℂ) (FLISO3.wC χ c K (P z) i)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`JOIN68.IsPi`](VERIFY-DEFINITIONS.md#def-join68-ispi), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua), [`CLHALF.lab`](VERIFY-DEFINITIONS.md#def-clhalf-lab), [`APPB.St`](VERIFY-DEFINITIONS-7.md#def-appb-st), [`APPB.IsFlatChart`](VERIFY-DEFINITIONS-7.md#def-appb-isflatchart), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc).

```text
'ClusterFan.Flat_chart_compare' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Flatcharts.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-5). Status: formal proof.

Note: Flat_chart_cover: the image, the covering map, the fibres and the antiholomorphic coordinates. Flat_chart_atlas: the flat charts are the charts of the complex structure of the space, and two of them differ by a real invertible matrix near each point.

<a id="thm-clusterfan-flat-chart-cover"></a>
**Lean theorem** `ClusterFan.Flat_chart_cover` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Flat_chart_cover {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (hM : F16.IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
  (hk : F74.IsDecoration cs χ k) {P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)} (hP : JOIN68.IsPi cs χ k P) :
  (∀ (z : CLCHART.VC cs), P z ∈ CLHALF.CS χ ↔ z ∈ CLCHART.Reg cs) ∧
    (∀ (h : ∀ (z : ↑(CLCHART.Reg cs)), P ↑z ∈ CLHALF.CS χ),
        (IsCoveringMap fun (z : ↑(CLCHART.Reg cs)) => ⟨P ↑z, ⋯⟩) ∧
          IsQuotientCoveringMap (fun (z : ↑(CLCHART.Reg cs)) => ⟨P ↑z, ⋯⟩) W ∧
            Function.Surjective fun (z : ↑(CLCHART.Reg cs)) => ⟨P ↑z, ⋯⟩) ∧
      (∀ (z z' : ↑(CLCHART.Reg cs)), P ↑z = P ↑z' ↔ ∃ (g : W), g • z' = z) ∧
        ∀ z₀ ∈ CLCHART.Reg cs,
          ∀ (c' : B → B →₀ ℝ) (hc' : FANCHAR.Lists χ c') (g : W),
            z₀ ∈ APPB.St cs χ k c' g →
              ∀ (Q : CLCHART.VC cs → B → ℂ),
                APPB.IsFlatChart k P z₀ hc' g Q →
                  ∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (β : Finset B) (K : B → VIII10A.Lbl cs → ℝ),
                    FLISO3.IsK χ c K →
                      P z₀ ∈ FLISO3.UA χ hc β →
                        ∃ (L : (B → ℂ) ≃ₗ[ℂ] B → ℂ),
                          ∀ᶠ (z : CLCHART.VC cs) in nhds z₀,
                            ∀ (i : B), FLISO3.wC χ c K (P z) i = (starRingEnd ℂ) (L (Q z) i)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`JOIN68.IsPi`](VERIFY-DEFINITIONS.md#def-join68-ispi), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`APPB.St`](VERIFY-DEFINITIONS-7.md#def-appb-st), [`APPB.IsFlatChart`](VERIFY-DEFINITIONS-7.md#def-appb-isflatchart), [`FLISO3.IsK`](VERIFY-DEFINITIONS.md#def-fliso3-isk), [`FLISO3.UA`](VERIFY-DEFINITIONS.md#def-fliso3-ua), [`FLISO3.wC`](VERIFY-DEFINITIONS.md#def-fliso3-wc).

```text
'ClusterFan.Flat_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Flatcharts.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-flat-chart-atlas"></a>
**Lean theorem** `ClusterFan.Flat_chart_atlas` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Flat_chart_atlas {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (hM : F16.IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}
  (hk : F74.IsDecoration cs χ k) {P : CLCHART.VC cs → ↑(VIII10A.TT χ) × ↑(VIII10A.TT χ)} (hP : JOIN68.IsPi cs χ k P)
  {z₀ : CLCHART.VC cs} (h0 : z₀ ∈ CLCHART.Reg cs) {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) {g : W}
  (hg : z₀ ∈ APPB.St cs χ k c g) {Q : CLCHART.VC cs → B → ℂ} (hQ : APPB.IsFlatChart k P z₀ hc g Q) :
  (∃ (e : OpenPartialHomeomorph (↑(CLCHART.Reg cs)) (B → ℂ)), ⟨z₀, h0⟩ ∈ e.source ∧ ∀ z ∈ e.source, ↑e z = Q ↑z) ∧
    ∀ᶠ (z₁ : CLCHART.VC cs) in nhds z₀,
      z₁ ∈ CLCHART.Reg cs →
        ∀ (c₁ : B → B →₀ ℝ) (hc₁ : FANCHAR.Lists χ c₁) (g₁ : W),
          z₁ ∈ APPB.St cs χ k c₁ g₁ →
            ∀ (Q₁ : CLCHART.VC cs → B → ℂ),
              APPB.IsFlatChart k P z₁ hc₁ g₁ Q₁ →
                ∃ (N : Matrix B B ℝ),
                  IsUnit N ∧ ∀ᶠ (z : CLCHART.VC cs) in nhds z₁, Q₁ z = (N.map Complex.ofReal).mulVec (Q z)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`JOIN68.IsPi`](VERIFY-DEFINITIONS.md#def-join68-ispi), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`APPB.St`](VERIFY-DEFINITIONS-7.md#def-appb-st), [`APPB.IsFlatChart`](VERIFY-DEFINITIONS-7.md#def-appb-isflatchart).

```text
'ClusterFan.Flat_chart_atlas' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Flatcharts.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-6). Status: formal proof.

Note: Flat_functions_solutions is part (1), Flat_functions_conjugate is part (2).

<a id="thm-clusterfan-flat-functions-solutions"></a>
**Lean theorem** `ClusterFan.Flat_functions_solutions` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Flat_functions_solutions {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (hM : F16.IsIrreducible M) (e : ↑(CLCHART.Reg cs))
  (f : (B → ℂ) → ℂ) : APPB6.IsFlatFunction cs χ f (CLFOLDOPP.vc cs ↑e) ↔ FLISO3.IsSolP cs χ f (CLFOLDOPP.vc cs ↑e)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`APPB6.IsFlatFunction`](VERIFY-DEFINITIONS-7.md#def-appb6-isflatfunction), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`FLISO3.IsSolP`](VERIFY-DEFINITIONS.md#def-fliso3-issolp).

```text
'ClusterFan.Flat_functions_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M` and the hypotheses that the statement names.

The proof is in `Library/Steps/Flatconj.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-flat-functions-conjugate"></a>
**Lean theorem** `ClusterFan.Flat_functions_conjugate` (import `ClusterFan.PrintedProofs`). New in this release.

```lean
theorem ClusterFan.Flat_functions_conjugate {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} (e : ↑(CLCHART.Reg cs)) (f : (B → ℂ) → ℂ)
  (h : FLISO3.IsSolP cs χ f (FLISO3.bar (CLFOLDOPP.vc cs ↑e))) :
  FLISO3.IsSolP cs χ (fun (x : B → ℂ) => (starRingEnd ℂ) (f (FLISO3.bar x))) (CLFOLDOPP.vc cs ↑e)
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`FLISO3.IsSolP`](VERIFY-DEFINITIONS.md#def-fliso3-issolp), [`FLISO3.bar`](VERIFY-DEFINITIONS-7.md#def-fliso3-bar), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc).

```text
'ClusterFan.Flat_functions_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W` and the hypotheses that the statement names.

The proof is in `Library/Steps/Flatconj.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma B.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#geometry-b-7). Status: formal proof.

<a id="thm-clusterfan-lemma-vi-44-a"></a>
**Lean theorem** `ClusterFan.Lemma_VI_44_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_VI_44_a : FLISO8.UNIT_FLISO8
```

This is the same proposition as in `ClusterFan.Lemma_VI_29`: [statement](#thm-clusterfan-lemma-vi-29).

```text
'ClusterFan.Lemma_VI_44_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

The proof is in `Library/Steps/Fliso8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-vi-44-b"></a>
**Lean theorem** `ClusterFan.Lemma_VI_44_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_VI_44_b : HOLA1.UNIT_HOLA1

def HOLA1.UNIT_HOLA1 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
  (Fintype.card B = 1 → CLFOLDOPP.HolForm cs χ) ∧
    (Fintype.card B = 1 →
        (∀ (c : ℂ),
            c ≠ 0 →
              ∃ (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)),
                CLFOLDOPP.IsPer cs χ Φ ∧
                  ∀ (e : ↑(CLCHART.Reg cs)) (α : CLHALF.Idx χ) (i : B),
                    CLHALF.wm χ α (↑(Φ (CLFOLDOPP.oc cs e))) i = ↑((↑α.1 i) i) * (c * CLFOLDOPP.vc cs (↑e) i ^ 2)) ∧
          ∀ (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)),
            CLFOLDOPP.IsPer cs χ Φ →
              ∃ (c : ℂ),
                c ≠ 0 ∧
                  ∀ (e : ↑(CLCHART.Reg cs)) (α : CLHALF.Idx χ) (i : B),
                    CLHALF.wm χ α (↑(Φ (CLFOLDOPP.oc cs e))) i = ↑((↑α.1 i) i) * (c * CLFOLDOPP.vc cs (↑e) i ^ 2)) ∧
      ((∀ (i j : B), i ≠ j → M.M i j = 2) →
        CLFOLDOPP.HolForm cs χ ∧
          ∀ (a : B → ℂ),
            (∀ (j : B), a j ≠ 0) →
              ∃ (Φ : CLFOLDOPP.Orb cs ≃ₜ ↑(CLHALF.CS χ)),
                CLFOLDOPP.IsPer cs χ Φ ∧
                  ∀ (e : ↑(CLCHART.Reg cs)) (α : CLHALF.Idx χ) (i : B),
                    CLHALF.wm χ α (↑(Φ (CLFOLDOPP.oc cs e))) i =
                      ∑ j : B, ↑((↑α.1 i) j) * (a j * CLFOLDOPP.vc cs (↑e) j ^ 2))
```

Definitions of the project: [`CLFOLDOPP.IsPer`](VERIFY-DEFINITIONS.md#def-clfoldopp-isper), [`CLFOLDOPP.oc`](VERIFY-DEFINITIONS.md#def-clfoldopp-oc), [`CLFOLDOPP.vc`](VERIFY-DEFINITIONS.md#def-clfoldopp-vc), [`CLCHART.Reg`](VERIFY-DEFINITIONS.md#def-clchart-reg), [`CLHALF.CS`](VERIFY-DEFINITIONS.md#def-clhalf-cs), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`CLHALF.wm`](VERIFY-DEFINITIONS.md#def-clhalf-wm), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLFOLDOPP.Orb`](VERIFY-DEFINITIONS.md#def-clfoldopp-orb), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`CLCHART.instTopologicalSpaceVC`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacevc), [`CLHALF.Idx`](VERIFY-DEFINITIONS.md#def-clhalf-idx), [`CLFOLDOPP.HolForm`](VERIFY-DEFINITIONS.md#def-clfoldopp-holform), [`CLCHART.instMulActionElemVCReg`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionelemvcreg).

```text
'ClusterFan.Lemma_VI_44_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

The proof is in `Library/Steps/Hola1.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-vi-44-c"></a>
**Lean theorem** `ClusterFan.Lemma_VI_44_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_VI_44_c : CLMFD.UNIT_CLMFD
```

This is the same proposition as in `ClusterFan.Theorem_10_9_c`: [entry 1.22](VERIFY.md#entry-1-22).

```text
'ClusterFan.Lemma_VI_44_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

The proof is in `Library/Steps/Clmfd.lean`, with a hand proof and a fidelity statement in the comments.
