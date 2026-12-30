# The statements of the fan paper

*Cluster parking functions and the doubled cluster fan*

This file belongs to `VERIFY.md`. It has one entry for each numbered statement, with the exact Lean statement of each theorem as Lean prints it. A theorem that has its statement in another entry has a link. Each theorem uses only axioms from `propext`, `Classical.choice` and `Quot.sound`. The conventions are in Section 1 of `VERIFY.md`; commit, toolchain, commands and limits are in Sections 4 to 6 there. To see one theorem in Lean, use the commands of part 8 of any entry of `VERIFY.md` with its name; the entry gives the file to import.

## Main Theorem

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-main-theorem). Status: formal proof.

Note: the homotopy Cohen-Macaulay property and the wedges for the links, for all elements of the dihedral group: Dihedral_homotopy.

- `ClusterFan.Main_Theorem_a`: [entry 1.1](VERIFY.md#entry-1-1).

- `ClusterFan.Main_Theorem_b`: [entry 1.2](VERIFY.md#entry-1-2).

- `ClusterFan.Main_Theorem_c`: [entry 1.3](VERIFY.md#entry-1-3).

- `ClusterFan.Main_Theorem_d`: [entry 1.5](VERIFY.md#entry-1-5).

- `ClusterFan.Dihedral_homotopy`: [entry 1.4](VERIFY.md#entry-1-4).

## Theorem A (sign law)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-a). Status: formal proof.

Note: part (5) of Printed_Theorem_4_11_and_Theorem_A has the theorem with the printed proof.

- `ClusterFan.Theorem_A`: [entry 1.6](VERIFY.md#entry-1-6).

- `ClusterFan.Printed_Theorem_4_11_and_Theorem_A`: [statement](#thm-clusterfan-printed-theorem-4-11-and-theorem-a).

## Definition 1.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-1-1). Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

## Definition 1.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-1-2). Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

## Theorem B

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-b). Status: formal proof.

Note: Printed_Theorem_B_1 is part (1) for m = 1, with the steps of the printed proof.

- `ClusterFan.Theorem_B_a`: [entry 1.7](VERIFY.md#entry-1-7).

- `ClusterFan.Theorem_B_b`: [entry 1.8](VERIFY.md#entry-1-8).

- `ClusterFan.Theorem_B_c`: [entry 1.9](VERIFY.md#entry-1-9).

- `ClusterFan.Theorem_B_d`: [entry 1.10](VERIFY.md#entry-1-10).

<a id="thm-clusterfan-printed-theorem-b-1"></a>
**Lean theorem** `ClusterFan.Printed_Theorem_B_1` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Printed_Theorem_B_1 : PRINTFAN.UNIT_PRINTFAN

def PRINTFAN.UNIT_PRINTFAN : Prop :=
FANCOUNT.UNIT_FANCOUNT
```

`FANCOUNT.UNIT_FANCOUNT` is the statement of `ClusterFan.Theorem_B_a`: [entry 1.7](VERIFY.md#entry-1-7).

```text
'ClusterFan.Printed_Theorem_B_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintFan.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem C (reflections)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-c). Status: formal proof.

Note: the homotopy Cohen-Macaulay property and the wedges for the links: Reflections_homotopy.

- `ClusterFan.Theorem_C`: [entry 1.11](VERIFY.md#entry-1-11).

- `ClusterFan.Reflections_homotopy`: [entry 1.12](VERIFY.md#entry-1-12).

## Theorem D (rotations)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-d). Status: formal proof.

- `ClusterFan.Theorem_D_a`: [entry 1.13](VERIFY.md#entry-1-13).

- `ClusterFan.Theorem_D_b`: [entry 1.5](VERIFY.md#entry-1-5).

## Lemma 2.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-1). Status: formal proof.

<a id="thm-clusterfan-lemma-2-1"></a>
**Lean theorem** `ClusterFan.Lemma_2_1` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_2_1 : FANPLACE.LEMN

def FANPLACE.LEMN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ∀ (x y : ℤ × B),
              FANPLACE.Pl χ x →
                FANPLACE.Pl χ y →
                  ((0 ≤ x.1 - y.1 →
                        x.1 - y.1 ≤ ↑χ.order - 1 → 0 ≤ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y)) ∧
                      (x.1 = y.1 → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) = if x = y then 1 else 0)) ∧
                    ((FANPLACE.dd χ (x.1 + ↑χ.order, st x.2) = -FANPLACE.dd χ x ∧
                          FANPLACE.ll χ ω (x.1 + ↑χ.order, st x.2) = -FANPLACE.ll χ ω x ∧
                            FANPLACE.dd χ (x.1 + 2, x.2) =
                                ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.dd χ x) ∧
                              FANPLACE.ll χ ω (x.1 + 2, x.2) =
                                  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                    (FANPLACE.ll χ ω x) ∧
                                FANPLACE.dd χ (x.1 + ↑χ.order + 2, st x.2) =
                                    -((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                        (FANPLACE.dd χ x) ∧
                                  FANPLACE.ll χ ω (x.1 + ↑χ.order + 2, st x.2) =
                                    -((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                        (FANPLACE.ll χ ω x)) ∧
                        (1 ≤ y.1 - x.1 →
                          y.1 - x.1 ≤ ↑χ.order → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) ≤ 0)) ∧
                      (y.1 - x.1 = 1 ∨ x.1 - y.1 = ↑χ.order - 1 ∨ y.1 - x.1 = ↑χ.order + 1 →
                          FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) = 0) ∧
                        (FANPLACE.dd χ x = FANPLACE.ll χ ω x - FANPLACE.ll χ ω (x.1 + 2, x.2) ∧
                            FANPLACE.dd χ x =
                                FANPLACE.ll χ ω x -
                                  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                    (FANPLACE.ll χ ω x) ∧
                              FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) =
                                  -FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω (x.1 + 2, x.2)) ∧
                                (x.1 = y.1 →
                                  FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (y.1 + 2, y.2)) =
                                    if x = y then -1 else 0)) ∧
                          FANPLACE.dd χ (x.1 + 2, x.2) + FANPLACE.dd χ x =
                            ∑ j : B, FANPLACE.Gm M x.2 j • FANPLACE.dd χ (x.1 + 1, j)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.Gm`](VERIFY-DEFINITIONS.md#def-fanplace-gm), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `FANPLACE.Pl χ x`, `FANPLACE.Pl χ y`.

The proof is in `Library/Steps/Fanplace.lean`, with a hand proof and a fidelity statement in the comments.

## Definition 2.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-2). Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

## Definition 2.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-3). Status: definition, nothing to prove.

Note: a definition; it is part of the Lean statements that use it.

## Lemma 2.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-4). Status: formal proof.

<a id="thm-clusterfan-lemma-2-4"></a>
**Lean theorem** `ClusterFan.Lemma_2_4` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_2_4 : FANJOIN.LEM24

def FANJOIN.LEM24 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          FANJOIN.IsStar cs st →
            Set.BijOn (FANJOIN.bt χ) {x : ℤ × B | FANPLACE.Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ ↑χ.order + 1} ↑(F16.aPos cs) ∧
              ((∃ (p : (B →₀ ℝ) → ℤ), FANJOIN.IsPosition χ p) ∧
                  ∀ (p : (B →₀ ℝ) → ℤ),
                    FANJOIN.IsPosition χ p →
                      ∀ (x : ℤ × B), FANPLACE.Pl χ x → 0 ≤ x.1 → x.1 ≤ ↑χ.order + 1 → p (FANJOIN.bt χ x) = x.1) ∧
                (∀ (x : ℤ × B),
                    FANPLACE.Pl χ x →
                      0 ≤ x.1 → x.1 ≤ ↑χ.order + 1 → FANPLACE.ll χ ω x = (FANJOIN.lamb χ ω) (FANJOIN.bt χ x)) ∧
                  ((∀ (C : (B →₀ ℝ) → (B →₀ ℝ) → Prop),
                        FANJOIN.IsFZ cs χ C →
                          ∀ (x y : ℤ × B),
                            FANPLACE.Pl χ x →
                              FANPLACE.Pl χ y →
                                x ≠ y →
                                  0 ≤ x.1 - y.1 →
                                    x.1 - y.1 ≤ ↑χ.order + 1 →
                                      (C (FANJOIN.lab χ st x) (FANJOIN.lab χ st y) ↔
                                          FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) ∧
                                        (C (FANJOIN.lab χ st y) (FANJOIN.lab χ st x) ↔
                                          FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0)) ∧
                      FANJOIN.IsFZ cs χ (F16.Compat χ)) ∧
                    ∀ (x : ℤ × B),
                      FANPLACE.Pl χ x →
                        FANJOIN.lab χ st (x.1 + 2, x.2) = F49.tauC χ true (F49.tauC χ false (FANJOIN.lab χ st x))
```

Definitions of the project: [`FANJOIN.IsFZ`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isfz), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`FANJOIN.bt`](VERIFY-DEFINITIONS-2.md#def-fanjoin-bt), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANJOIN.lamb`](VERIFY-DEFINITIONS-2.md#def-fanjoin-lamb), [`FANJOIN.IsPosition`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isposition), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat), [`FANJOIN.lab`](VERIFY-DEFINITIONS-2.md#def-fanjoin-lab), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_2_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANJOIN.IsStar cs st`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 2.5 (the cluster fan)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-5). Status: formal proof.

<a id="thm-clusterfan-theorem-2-5"></a>
**Lean theorem** `ClusterFan.Theorem_2_5` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_2_5 : FANREST.FAN

def FANREST.FAN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s : ℤ),
          (∀ (Z : Finset (ℤ × B)), FANPLACE.Fam χ ω (s - 1) Z → ∀ Y ⊆ Z, FANPLACE.Fam χ ω (s - 1) Y) ∧
            (∀ (Z : Finset (ℤ × B)),
                FANPLACE.Fam χ ω (s - 1) Z → LinearIndependent ℝ fun (z : ↥Z) ↦ FANPLACE.dd χ ↑z) ∧
              (∀ (Z Z' : Finset (ℤ × B)),
                  FANPLACE.Fam χ ω (s - 1) Z →
                    FANPLACE.Fam χ ω (s - 1) Z' → FANREST.pos χ Z ∩ FANREST.pos χ Z' = FANREST.pos χ (Z ∩ Z')) ∧
                (∀ (v : B →₀ ℝ), ∃ (Z : Finset (ℤ × B)), FANPLACE.Fam χ ω (s - 1) Z ∧ v ∈ FANREST.pos χ Z) ∧
                  (∀ (Z Z' : Finset (ℤ × B)),
                      FANPLACE.Fam χ ω (s - 1) Z →
                        FANPLACE.Fam χ ω (s - 1) Z' → FANREST.pos χ Z = FANREST.pos χ Z' → Z = Z') ∧
                    ∀ (Z : Finset (ℤ × B)),
                      FANPLACE.Fam χ ω (s - 1) Z →
                        Z.card ≤ Fintype.card B ∧
                          ∃ (F : Finset (ℤ × B)), FANPLACE.Fam χ ω (s - 1) F ∧ Z ⊆ F ∧ F.card = Fintype.card B
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANREST.pos`](VERIFY-DEFINITIONS-2.md#def-fanrest-pos), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

```text
'ClusterFan.Theorem_2_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`.

The proof is in `Library/Steps/Fanrest.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 2.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-6). Status: formal proof.

Note: m = 1: Lemma_2_6; m >= 2: the last part of Lemma_11_3 (clause S113).

<a id="thm-clusterfan-lemma-2-6"></a>
**Lean theorem** `ClusterFan.Lemma_2_6` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_2_6 : FANPLACE.TRI

def FANPLACE.TRI : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s : ℤ) (Z : Finset (ℤ × B)),
          FANPLACE.Fam χ ω s Z →
            (∀ (g : ℤ × B → ℝ) (v : B →₀ ℝ),
                v = ∑ z ∈ Z, g z • FANPLACE.dd χ z →
                  ∀ a ∈ Z,
                    ((∀ z ∈ Z, a.1 < z.1 → g z = 0) → g a = FANPLACE.ip M v (FANPLACE.ll χ ω a)) ∧
                      ((∀ z ∈ Z, z.1 < a.1 → g z = 0) → g a = -FANPLACE.ip M v (FANPLACE.ll χ ω (a.1 + 2, a.2)))) ∧
              (LinearIndependent ℝ fun (z : ↥Z) ↦ FANPLACE.dd χ ↑z) ∧
                LinearIndependent ℝ fun (z : ↥Z) ↦ FANPLACE.ll χ ω ↑z
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

```text
'ClusterFan.Lemma_2_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANPLACE.Fam χ ω s Z`.

The proof is in `Library/Steps/Fanplace.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-3"></a>
**Lean theorem** `ClusterFan.Lemma_11_3` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_3 : VIII11M.UNIT_VIII11M

def VIII11M.UNIT_VIII11M : Prop :=
∀ {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [inst_3 : Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃! st : B → B,
            ∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) ∧
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              VIII11M.S113 cs χ st m ∧
                VIII11M.S114 cs χ st m ∧
                  VIII11M.S116 cs χ st m ∧
                    VIII11M.S117 cs χ st m ∧
                      VIII11M.S118 cs χ st m ∧
                        VIII11M.S1116 cs χ st m ∧
                          VIII11M.S1117 cs χ st m ∧
                            VIII11M.S1118 cs χ st m ∧
                              VIII11M.S1119 cs χ st m ∧ VIII11M.S1121 cs χ st m ∧ VIII11M.S1123 cs χ st m
```

Definitions of the project: [`VIII11M.S1116`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1116), [`VIII11M.S1118`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1118), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII11M.S1119`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1119), [`VIII11M.S118`](VERIFY-DEFINITIONS-3.md#def-viii11m-s118), [`VIII11M.S114`](VERIFY-DEFINITIONS-3.md#def-viii11m-s114), [`VIII11M.S117`](VERIFY-DEFINITIONS-3.md#def-viii11m-s117), [`VIII11M.S1121`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1121), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`VIII11M.S113`](VERIFY-DEFINITIONS-3.md#def-viii11m-s113), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.S1123`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1123), [`VIII11M.S116`](VERIFY-DEFINITIONS-3.md#def-viii11m-s116), [`VIII11M.S1117`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1117), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 2.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-7). Status: formal proof.

Note: m >= 2: Lemma_11_3; m = 1: Lemma_2_4 and Theorem_2_5, and clause LIFTS of Cut_spaces_m for the two readings of a cluster.

- `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

- `ClusterFan.Lemma_2_4`: [statement](#thm-clusterfan-lemma-2-4).

- `ClusterFan.Theorem_2_5`: [statement](#thm-clusterfan-theorem-2-5).

<a id="thm-clusterfan-cut-spaces-m"></a>
**Lean theorem** `ClusterFan.Cut_spaces_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Cut_spaces_m : MLWEAK.UNIT_MLWEAK

def MLWEAK.UNIT_MLWEAK : Prop :=
(∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
    (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              ∀ (m : ℕ),
                2 ≤ m →
                  MLWEAK.WINDOW χ ω st m ∧ MLWEAK.MATW χ ω st m ∧ MLWEAK.CHARW χ ω st m ∧ MLWEAK.CUTW χ ω st m) ∧
  MLWEAK.BRIDGE ∧ MLWEAK.LIFTS
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`MLWEAK.MATW`](VERIFY-DEFINITIONS-3.md#def-mlweak-matw), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`MLWEAK.BRIDGE`](VERIFY-DEFINITIONS-3.md#def-mlweak-bridge), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`MLWEAK.WINDOW`](VERIFY-DEFINITIONS-3.md#def-mlweak-window), [`MLWEAK.CUTW`](VERIFY-DEFINITIONS-3.md#def-mlweak-cutw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MLWEAK.CHARW`](VERIFY-DEFINITIONS-3.md#def-mlweak-charw), [`MLWEAK.LIFTS`](VERIFY-DEFINITIONS-3.md#def-mlweak-lifts), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

```text
'ClusterFan.Cut_spaces_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Mlweak.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 2.8 (exchange relation)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-2-8). Status: formal proof.

Note: all m >= 1.

<a id="thm-clusterfan-exchange-lemma"></a>
**Lean theorem** `ClusterFan.Exchange_lemma` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Exchange_lemma : FANEXCH.UNIT_FANEXCH

def FANEXCH.UNIT_FANEXCH : Prop :=
∀ {B W : Type} [inst : Fintype B] [DecidableEq B] [inst_2 : Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∃! st : B → B,
            ∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) ∧
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              FANEXCH.EXCH cs χ st m
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANEXCH.EXCH`](VERIFY-DEFINITIONS-2.md#def-fanexch-exch), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Exchange_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fanexch.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-1). Status: formal proof.

<a id="thm-clusterfan-lemma-3-1"></a>
**Lean theorem** `ClusterFan.Lemma_3_1` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_1 : VIII1STEP.UNIT_VIII1STEP

def VIII1STEP.UNIT_VIII1STEP : Prop :=
(∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          VIII1STEP.L31 cs χ ω ∧
            VIII1STEP.L35 cs χ ω ∧
              VIII1STEP.L313 cs χ ∧
                VIII1STEP.L58 χ ω ∧
                  VIII1STEP.L71 χ ∧
                    VIII1STEP.LD χ ∧
                      VIII1STEP.L107 cs χ ω ∧
                        (∃ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))), F74.IsDecoration cs χ k) ∧
                          ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                            F74.IsDecoration cs χ k →
                              VIII1STEP.L96 cs χ ω k ∧ (Fintype.card B = 2 → VIII1STEP.L92 cs χ ω k)) ∧
  ∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), VIII1STEP.L73 cs χ
```

Definitions of the project: [`VIII1STEP.L73`](VERIFY-DEFINITIONS-3.md#def-viii1step-l73), [`VIII1STEP.L96`](VERIFY-DEFINITIONS-3.md#def-viii1step-l96), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII1STEP.L31`](VERIFY-DEFINITIONS-3.md#def-viii1step-l31), [`VIII1STEP.L35`](VERIFY-DEFINITIONS-3.md#def-viii1step-l35), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII1STEP.L71`](VERIFY-DEFINITIONS-3.md#def-viii1step-l71), [`VIII1STEP.LD`](VERIFY-DEFINITIONS-3.md#def-viii1step-ld), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`VIII1STEP.L313`](VERIFY-DEFINITIONS-3.md#def-viii1step-l313), [`VIII1STEP.L92`](VERIFY-DEFINITIONS-3.md#def-viii1step-l92), [`VIII1STEP.L107`](VERIFY-DEFINITIONS-3.md#def-viii1step-l107), [`VIII1STEP.L58`](VERIFY-DEFINITIONS-3.md#def-viii1step-l58), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.2 (cut formula)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-2). Status: formal proof.

<a id="thm-clusterfan-lemma-3-2-a"></a>
**Lean theorem** `ClusterFan.Lemma_3_2_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_2_a : FANCUTF.UNIT_FANCUTF

def FANCUTF.UNIT_FANCUTF : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        (∀ (s : ℤ) (i : B) (m : ℤ),
            s ≤ FANCHAR.time χ (a i) m →
              FANCHAR.time χ (a i) m ≤ s + ↑χ.order + 1 →
                ∀ n ≤ χ.order + 2,
                  FANCUTF.fwalk χ a s (FANCHAR.lft χ m (F16.xv χ (a i))) n =
                    if s + ↑n ≤ FANCHAR.time χ (a i) m then FANCHAR.lft χ m (F16.xv χ (a i))
                    else FANCUTF.gam χ (FANCHAR.lft χ m (F16.xv χ (a i)))) ∧
          ((∀ (s : ℤ) (v : B →₀ ℝ), FANCUTF.fwalk χ a s v (χ.order + 2) = FANCUTF.gam χ v) ∧
              ∀ (p : ℤ) (v : B →₀ ℝ), FANTRUNC.CR χ a p (FANTRUNC.CR χ a p v) = v) ∧
            ∀ b ∈ F16.aPos cs,
              ∀ (n : ℤ) (N : B → ℤ) (g : B → ℝ),
                (∀ (i : B),
                    FANCHAR.time χ b n - ↑χ.order ≤ FANCHAR.time χ (a i) (N i) ∧
                      FANCHAR.time χ (a i) (N i) ≤ FANCHAR.time χ b n + 1) →
                  FANCHAR.lft χ n b = ∑ i : B, g i • FANCHAR.lft χ (N i) (a i) →
                    ∀ (s : ℤ),
                      FANCHAR.time χ b n - ↑χ.order - 1 ≤ s →
                        s ≤ FANCHAR.time χ b n + 2 →
                          (FANCUTF.yv χ a s N g =
                              FANCUTF.gam χ (FANCHAR.lft χ n (F16.xv χ b)) +
                                ∑ i : B,
                                  if s ≤ FANCHAR.time χ (a i) (N i) then g i • FANCHAR.lft χ (N i) (a i) else 0) ∧
                            (FANCUTF.yv χ a s N g =
                                FANCHAR.lft χ n (F16.xv χ b) -
                                  ∑ i : B,
                                    if FANCHAR.time χ (a i) (N i) < s then g i • FANCHAR.lft χ (N i) (a i) else 0) ∧
                              FANCUTF.yv χ a s N g =
                                FANTRUNC.walk χ a (FANCHAR.time χ b n + 2)
                                  (FANCUTF.gam χ (FANCHAR.lft χ n (F16.xv χ b))) (FANCHAR.time χ b n + 2 - s).toNat
```

Definitions of the project: [`FANCUTF.fwalk`](VERIFY-DEFINITIONS-2.md#def-fancutf-fwalk), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANTRUNC.walk`](VERIFY-DEFINITIONS-2.md#def-fantrunc-walk), [`FANCUTF.yv`](VERIFY-DEFINITIONS-2.md#def-fancutf-yv), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANCUTF.gam`](VERIFY-DEFINITIONS-2.md#def-fancutf-gam), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FANTRUNC.CR`](VERIFY-DEFINITIONS.md#def-fantrunc-cr), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_3_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`.

The proof is in `Library/Steps/Fancutf.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-3-2-b"></a>
**Lean theorem** `ClusterFan.Lemma_3_2_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_2_b : FANBRU.SUBWORD

def FANBRU.SUBWORD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            (∀ (s : ℤ) (v : B →₀ ℝ),
                FANBRU.Cs χ a s (((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ (s + 1))) v) =
                  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ s * FANBRU.cC χ a s)) v) ∧
              ∀ (b : ℤ × B) (Z : Finset (ℤ × B)) (g : ℤ × B → ℝ),
                FANPLACE.Pl χ b →
                  (∀ x ∈ Z, FANCONE.Lif χ a x ∧ b.1 - ↑χ.order ≤ x.1 ∧ x.1 ≤ b.1 + 1) →
                    FANPLACE.dd χ b = ∑ x ∈ Z, g x • FANPLACE.dd χ x →
                      ∀ (s : ℤ) (n : ℕ),
                        b.1 - ↑χ.order - 1 ≤ s →
                          s + ↑n = b.1 + 1 →
                            FANPLACE.ll χ ω b - ∑ x ∈ Z with x.1 < s, g x • FANPLACE.dd χ x =
                              ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ s * FANBRU.cW χ a s n))
                                ((1 / 2) • ω b.2)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`FANBRU.cW`](VERIFY-DEFINITIONS-2.md#def-fanbru-cw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANBRU.cC`](VERIFY-DEFINITIONS-2.md#def-fanbru-cc), [`FANBRU.Cs`](VERIFY-DEFINITIONS-2.md#def-fanbru-cs), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_3_2_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`.

The proof is in `Library/Steps/Fanbru.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-3). Status: formal proof.

<a id="thm-clusterfan-lemma-3-3"></a>
**Lean theorem** `ClusterFan.Lemma_3_3` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_3 : FANBRU.BRUHAT

def FANBRU.BRUHAT : Prop :=
∀ (B W : Type) [Fintype B] [inst : DecidableEq B] (M : CoxeterMatrix B) [inst_1 : Group W] [Finite W]
  (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ),
  F74.IsFundamentalWeights M ω →
    ∀ (u v : W) (i j : B),
      FANBRU.Br cs u v →
        FANPLACE.ip M ((1 / 2) • ω i) (((F16.CoxeterSystem.geometricRepresentation cs) v) ((1 / 2) • ω j)) ≤
            FANPLACE.ip M ((1 / 2) • ω i) (((F16.CoxeterSystem.geometricRepresentation cs) u) ((1 / 2) • ω j)) ∧
          (FANPLACE.ip M ((1 / 2) • ω i) (((F16.CoxeterSystem.geometricRepresentation cs) v) ((1 / 2) • ω j)) =
              FANPLACE.ip M ((1 / 2) • ω i) (((F16.CoxeterSystem.geometricRepresentation cs) u) ((1 / 2) • ω j)) →
            ∃ (g : W),
              ((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i) = (1 / 2) • ω i ∧
                ((F16.CoxeterSystem.geometricRepresentation cs) g)
                    (((F16.CoxeterSystem.geometricRepresentation cs) v) ((1 / 2) • ω j)) =
                  ((F16.CoxeterSystem.geometricRepresentation cs) u) ((1 / 2) • ω j))
```

Definitions of the project: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANBRU.Br`](VERIFY-DEFINITIONS-2.md#def-fanbru-br).

```text
'ClusterFan.Lemma_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights M ω`, `FANBRU.Br cs u v`.

The proof is in `Library/Steps/Fanbru.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 3.4 (truncation)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-4). Status: formal proof.

<a id="thm-clusterfan-proposition-3-4"></a>
**Lean theorem** `ClusterFan.Proposition_3_4` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_3_4 : FANTRUNC.UNIT_FANTRUNC

def FANTRUNC.UNIT_FANTRUNC : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        ∀ b ∈ F16.aPos cs,
          ∀ y ∈ F16.aPos cs,
            ∀ (n m : ℤ),
              -1 ≤ FANCHAR.time χ b n - FANCHAR.time χ y m →
                FANCHAR.time χ b n - FANCHAR.time χ y m ≤ ↑χ.order - 1 →
                  ∀ (N : B → ℤ) (g : B → ℝ),
                    (∀ (i : B),
                        FANCHAR.time χ b n - ↑χ.order ≤ FANCHAR.time χ (a i) (N i) ∧
                          FANCHAR.time χ (a i) (N i) ≤ FANCHAR.time χ b n + 1) →
                      FANCHAR.lft χ n b = ∑ i : B, g i • FANCHAR.lft χ (N i) (a i) →
                        (0 ≤
                            ∑ i : B,
                              if FANCHAR.time χ y m ≤ FANCHAR.time χ (a i) (N i) then
                                g i * FANTRUNC.ip M (FANCHAR.lft χ (N i) (a i)) (FANCHAR.lft χ m (F16.xv χ y))
                              else 0) ∧
                          (0 ≤
                              ∑ i : B,
                                if FANCHAR.time χ (a i) (N i) < FANCHAR.time χ y m then
                                  g i * FANTRUNC.ip M (FANCHAR.lft χ (N i) (a i)) (FANCHAR.lft χ m (F16.xv χ y))
                                else 0) ∧
                            ((∑ i : B,
                                    if FANCHAR.time χ y m ≤ FANCHAR.time χ (a i) (N i) then
                                      g i * FANTRUNC.ip M (FANCHAR.lft χ (N i) (a i)) (FANCHAR.lft χ m (F16.xv χ y))
                                    else 0) +
                                  ∑ i : B,
                                    if FANCHAR.time χ (a i) (N i) < FANCHAR.time χ y m then
                                      g i * FANTRUNC.ip M (FANCHAR.lft χ (N i) (a i)) (FANCHAR.lft χ m (F16.xv χ y))
                                    else 0) =
                                FANTRUNC.ip M (FANCHAR.lft χ n b) (FANCHAR.lft χ m (F16.xv χ y)) ∧
                              ((∑ i : B,
                                    if FANCHAR.time χ (a i) (N i) < FANCHAR.time χ y m then
                                      g i * FANTRUNC.ip M (FANCHAR.lft χ (N i) (a i)) (FANCHAR.lft χ m (F16.xv χ y))
                                    else 0) =
                                  0 →
                                ∃ (w : W),
                                  ((F16.CoxeterSystem.geometricRepresentation cs) w) (FANCHAR.lft χ n (F16.xv χ b)) =
                                      FANCHAR.lft χ n (F16.xv χ b) ∧
                                    ((F16.CoxeterSystem.geometricRepresentation cs) w)
                                        (FANTRUNC.walk χ a (FANCHAR.time χ y m) (FANCHAR.lft χ m (F16.xv χ y))
                                          (FANCHAR.time χ y m - FANCHAR.time χ b n + ↑χ.order).toNat) =
                                      FANCHAR.lft χ m (F16.xv χ y))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANTRUNC.walk`](VERIFY-DEFINITIONS-2.md#def-fantrunc-walk), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `b ∈ F16.aPos cs`, `y ∈ F16.aPos cs`, `-1 ≤ FANCHAR.time χ b n - FANCHAR.time χ y m`, `FANCHAR.time χ b n - FANCHAR.time χ y m ≤ ↑χ.order - 1`, `∀ (i : B), FANCHAR.time χ b n - ↑χ.order ≤ FANCHAR.time χ (a i) (N i) ∧ FANCHAR.time χ (a i) (N i) ≤ FANCHAR.time χ b n + 1`, `FANCHAR.lft χ n b = ∑ i : B, g i • FANCHAR.lft χ (N i) (a i)`.

The proof is in `Library/Steps/Fantrunc.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-5). Status: formal proof.

<a id="thm-clusterfan-lemma-3-5"></a>
**Lean theorem** `ClusterFan.Lemma_3_5` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_5 : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Lemma_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 3.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-6). Status: formal proof.

<a id="thm-clusterfan-theorem-3-6-a"></a>
**Lean theorem** `ClusterFan.Theorem_3_6_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_3_6_a : FANTRANS.UNIT_FANTRANS

def FANTRANS.UNIT_FANTRANS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANTRANS.Lists χ a →
        FANTRANS.Lists χ a' →
          ∀ (s : ℤ),
            (∀ (j : B), ∃! m' : ℤ, s ≤ FANTRANS.time χ m' (a' j) ∧ FANTRANS.time χ m' (a' j) ≤ s + ↑χ.order + 1) ∧
              (∀ (j : B) (m' : ℤ),
                  ∃! m : B → ℤ,
                    ∀ (i : B),
                      FANTRANS.time χ m' (a' j) - ↑χ.order ≤ FANTRANS.time χ (m i) (a i) ∧
                        FANTRANS.time χ (m i) (a i) ≤ FANTRANS.time χ m' (a' j) + 1) ∧
                (∀ (j : B) (m' : ℤ) (m : B → ℤ),
                    (∀ (i : B),
                        FANTRANS.time χ m' (a' j) - ↑χ.order ≤ FANTRANS.time χ (m i) (a i) ∧
                          FANTRANS.time χ (m i) (a i) ≤ FANTRANS.time χ m' (a' j) + 1) →
                      ∃! g : B → ℝ, (FANTRANS.shift χ m') (a' j) = ∑ i : B, g i • (FANTRANS.shift χ (m i)) (a i)) ∧
                  ∃! r : W,
                    ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ),
                      s ≤ FANTRANS.time χ m' (a' j) →
                        FANTRANS.time χ m' (a' j) ≤ s + ↑χ.order + 1 →
                          (∀ (i : B),
                              FANTRANS.time χ m' (a' j) - ↑χ.order ≤ FANTRANS.time χ (m i) (a i) ∧
                                FANTRANS.time χ (m i) (a i) ≤ FANTRANS.time χ m' (a' j) + 1) →
                            (FANTRANS.shift χ m') (a' j) = ∑ i : B, g i • (FANTRANS.shift χ (m i)) (a i) →
                              ((F16.CoxeterSystem.geometricRepresentation cs) r)
                                  ((FANTRANS.shift χ m') (F16.xv χ (a' j))) =
                                ∑ i : B,
                                  g i •
                                    if s ≤ FANTRANS.time χ (m i) (a i) then (FANTRANS.shift χ (m i)) (F16.xv χ (a i))
                                    else
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (FANTRANS.cox χ))
                                        ((FANTRANS.shift χ (m i)) (F16.xv χ (a i)))
```

Definitions of the project: [`FANTRANS.Lists`](VERIFY-DEFINITIONS-2.md#def-fantrans-lists), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANTRANS.time`](VERIFY-DEFINITIONS-2.md#def-fantrans-time), [`FANTRANS.shift`](VERIFY-DEFINITIONS-2.md#def-fantrans-shift), [`FANTRANS.cox`](VERIFY-DEFINITIONS-2.md#def-fantrans-cox), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_3_6_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANTRANS.Lists χ a`, `FANTRANS.Lists χ a'`.

The proof is in `Library/Steps/Fantrans.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-3-6-b"></a>
**Lean theorem** `ClusterFan.Theorem_3_6_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_3_6_b : FANTWO.UNIT_FANTWO

def FANTWO.UNIT_FANTWO : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          FANCHAR.IsWindow χ a a' G →
            (∀ (s : ℤ), ∃! r : W, FANTWO.IsTrans χ a a' G s r) ∧
              (∀ (s : ℤ) (j j' : B) (m m' : ℤ),
                  s ≤ FANCHAR.time χ (a' j) m →
                    FANCHAR.time χ (a' j) m ≤ s + ↑χ.order + 1 →
                      s ≤ FANCHAR.time χ (a' j') m' →
                        FANCHAR.time χ (a' j') m' ≤ s + ↑χ.order + 1 →
                          FANTRUNC.ip M (FANTWO.yG χ a a' G s j m) (FANTWO.yG χ a a' G s j' m') =
                            FANTRUNC.ip M (FANCHAR.lft χ m (F16.xv χ (a' j))) (FANCHAR.lft χ m' (F16.xv χ (a' j')))) ∧
                (∀ (s : ℤ) (r : W),
                    FANTWO.IsTrans χ a a' G s r →
                      (∀ (i : B) (m : ℤ),
                          FANCHAR.time χ (a i) m = s →
                            ((F16.CoxeterSystem.geometricRepresentation cs) r) (FANCHAR.lft χ m (F16.xv χ (a i))) =
                              FANCHAR.lft χ m (F16.xv χ (a i))) ∧
                        (∀ (r' : W),
                            FANTWO.IsTrans χ a a' G (s + 1) r' →
                              ∀ (v : B →₀ ℝ),
                                ((F16.CoxeterSystem.geometricRepresentation cs) r') v =
                                  FANTRUNC.CR χ a s
                                    (((F16.CoxeterSystem.geometricRepresentation cs) r) (FANTRUNC.CR χ a' s v))) ∧
                          ∀ (i : B) (m : ℤ),
                            s ≤ FANCHAR.time χ (a i) m →
                              FANCHAR.time χ (a i) m ≤ s + ↑χ.order + 1 →
                                ((F16.CoxeterSystem.geometricRepresentation cs) r⁻¹)
                                    (FANCHAR.lft χ m (F16.xv χ (a i))) =
                                  FANTRUNC.walk χ a' (FANCHAR.time χ (a i) m) (FANCHAR.lft χ m (F16.xv χ (a i)))
                                    (FANCHAR.time χ (a i) m - s).toNat) ∧
                  (∀ (a'' : B → B →₀ ℝ) (G'' : Matrix B B ℝ) (i0 : B),
                      FANCHAR.Lists χ a'' →
                        FANCHAR.IsWindow χ a a'' G'' →
                          (∀ (e : B), e ≠ i0 → a' e = a'' e) →
                            a' i0 ≠ a'' i0 →
                              ∀ (s p : ℤ),
                                FANCHAR.time χ (a' i0) p = s →
                                  ∀ (r r'' : W),
                                    FANTWO.IsTrans χ a a' G s r →
                                      FANTWO.IsTrans χ a a'' G'' s r'' →
                                        r'' = r ∨
                                          ∀ (v : B →₀ ℝ),
                                            ((F16.CoxeterSystem.geometricRepresentation cs) r'') v =
                                              ((F16.CoxeterSystem.geometricRepresentation cs) r)
                                                (v -
                                                  FANTRUNC.ip M (FANCHAR.lft χ p (a' i0)) v •
                                                    FANCHAR.lft χ p (a' i0))) ∧
                    ((∃! X : FANCHAR.HH B →ₗ[ℝ] B →₀ ℝ,
                          ∀ (i : B) (m : ℤ), X (FANCHAR.eA (i, m)) = FANCHAR.lft χ m (F16.xv χ (a i))) ∧
                        ∀ (s : ℤ),
                          (∃! Y : FANCHAR.HH B →ₗ[ℝ] B →₀ ℝ,
                              (∀ (i : B) (m : ℤ),
                                  s ≤ FANCHAR.time χ (a i) m →
                                    FANCHAR.time χ (a i) m ≤ s + ↑χ.order + 1 →
                                      Y (FANCHAR.eA (i, m)) = FANCHAR.lft χ m (F16.xv χ (a i))) ∧
                                ∀ (w : FANCHAR.HH B), Y ((FANCHAR.shft B) w) = -Y w) ∧
                            ∀ (X Y : FANCHAR.HH B →ₗ[ℝ] B →₀ ℝ),
                              (∀ (i : B) (m : ℤ), X (FANCHAR.eA (i, m)) = FANCHAR.lft χ m (F16.xv χ (a i))) →
                                (∀ (i : B) (m : ℤ),
                                    s ≤ FANCHAR.time χ (a i) m →
                                      FANCHAR.time χ (a i) m ≤ s + ↑χ.order + 1 →
                                        Y (FANCHAR.eA (i, m)) = FANCHAR.lft χ m (F16.xv χ (a i))) →
                                  (∀ (w : FANCHAR.HH B), Y ((FANCHAR.shft B) w) = -Y w) →
                                    (∀ (j : B) (m : ℤ),
                                        s ≤ FANCHAR.time χ (a' j) m →
                                          FANCHAR.time χ (a' j) m ≤ s + ↑χ.order + 1 →
                                            X (FANCHAR.eB χ a a' G (j, m)) = FANCHAR.lft χ m (F16.xv χ (a' j)) ∧
                                              Y (FANCHAR.eB χ a a' G (j, m)) = FANTWO.yG χ a a' G s j m) ∧
                                      ∀ w ∈ FANCHAR.spA χ a (Set.Icc (s - ↑χ.order) (s + ↑χ.order)),
                                        X w = 0 → Y w = 0 → w = 0) ∧
                      (∃! K : Matrix B B ℝ, FANTWO.IsBack χ a a' K) ∧
                        ∀ (K : Matrix B B ℝ),
                          FANTWO.IsBack χ a a' K →
                            FANTWO.Gz χ a a' G * FANTWO.Kz' χ a a' K = 1 ∧
                              G.det ≠ 0 ∧
                                ∃ (e : ℤ),
                                  (FANTWO.Gz χ a a' G).det = LaurentPolynomial.C G.det * LaurentPolynomial.T e
```

Definitions of the project: [`FANCHAR.shft`](VERIFY-DEFINITIONS-2.md#def-fanchar-shft), [`FANTWO.IsTrans`](VERIFY-DEFINITIONS-2.md#def-fantwo-istrans), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANTWO.Gz`](VERIFY-DEFINITIONS-2.md#def-fantwo-gz), [`FANTRUNC.walk`](VERIFY-DEFINITIONS-2.md#def-fantrunc-walk), [`FANTWO.yG`](VERIFY-DEFINITIONS-2.md#def-fantwo-yg), [`FANCHAR.eA`](VERIFY-DEFINITIONS-2.md#def-fanchar-ea), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANTWO.IsBack`](VERIFY-DEFINITIONS-2.md#def-fantwo-isback), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.eB`](VERIFY-DEFINITIONS-2.md#def-fanchar-eb), [`FANTRUNC.ip`](VERIFY-DEFINITIONS.md#def-fantrunc-ip), [`FANCHAR.spA`](VERIFY-DEFINITIONS-2.md#def-fanchar-spa), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FANTRUNC.CR`](VERIFY-DEFINITIONS.md#def-fantrunc-cr), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`FANTWO.Kz'`](VERIFY-DEFINITIONS-2.md#def-fantwo-kz-prime), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Theorem_3_6_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fantwo.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 3.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-7). Status: formal proof.

<a id="thm-clusterfan-corollary-3-7"></a>
**Lean theorem** `ClusterFan.Corollary_3_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_3_7 : FANTWO.UNIT_FANTWO
```

This is the same proposition as in `ClusterFan.Theorem_3_6_b`: [statement](#thm-clusterfan-theorem-3-6-b).

```text
'ClusterFan.Corollary_3_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fantwo.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-8). Status: formal proof.

<a id="thm-clusterfan-lemma-3-8"></a>
**Lean theorem** `ClusterFan.Lemma_3_8` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_8 : FANTWO.UNIT_FANTWO
```

This is the same proposition as in `ClusterFan.Theorem_3_6_b`: [statement](#thm-clusterfan-theorem-3-6-b).

```text
'ClusterFan.Lemma_3_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fantwo.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.9 (window lemma)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-9). Status: formal proof.

Note: m = 1: last clause of Lemma_3_9; m >= 2: clause WINDOW of Cut_spaces_m, where X(w) = 0 is enough.

<a id="thm-clusterfan-lemma-3-9"></a>
**Lean theorem** `ClusterFan.Lemma_3_9` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_9 : FANTWO.UNIT_FANTWO
```

This is the same proposition as in `ClusterFan.Theorem_3_6_b`: [statement](#thm-clusterfan-theorem-3-6-b).

```text
'ClusterFan.Lemma_3_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fantwo.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

## Lemma 3.10

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-10). Status: formal proof.

Note: part of Lemma_3_9.

- `ClusterFan.Lemma_3_9`: [statement](#thm-clusterfan-lemma-3-9).

## Proposition 3.11

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-11). Status: formal proof.

Note: m = 1: Proposition_3_10; m >= 2: clause MATW of Cut_spaces_m for all pairs with condition (1); Lemma_11_7 for linked pairs.

<a id="thm-clusterfan-proposition-3-10"></a>
**Lean theorem** `ClusterFan.Proposition_3_10` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_3_10 : FANCHAR.UNIT_FANCHAR

def FANCHAR.UNIT_FANCHAR : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              (∃! G : Matrix B B ℝ, FANCHAR.IsWindow χ a a' G) ∧
                ∀ (G : Matrix B B ℝ),
                  FANCHAR.IsWindow χ a a' G →
                    ((∃ (K : B → B → ℝ) (n : B → B → ℤ),
                          (∀ (i j : B),
                              K j i ≠ 0 →
                                ↑(HXT41.levIdx χ (a i)) ≤ FANCHAR.time χ (a' j) (n i j) ∧
                                  FANCHAR.time χ (a' j) (n i j) ≤ ↑(HXT41.levIdx χ (a i)) + ↑χ.order) ∧
                            (∀ (i : B), a i = ∑ j : B, K j i • FANCHAR.lft χ (n i j) (a' j)) ∧
                              ∀ (i : B) (m : ℤ),
                                FANCHAR.eA (i, m) = ∑ j : B, K j i • FANCHAR.eB χ a a' G (j, m + n i j)) ∧
                        LinearIndependent ℝ (FANCHAR.eB χ a a' G) ∧
                          Submodule.span ℝ (Set.range (FANCHAR.eB χ a a' G)) = ⊤) ∧
                      (Module.Finite ℝ ↥(FANCHAR.cutSeq χ a a' G) ∧
                          (∃! U : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G), FANCHAR.IsUp χ a a' G U) ∧
                            ∃! D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G), FANCHAR.IsDn χ a a' G D) ∧
                        ∀ (U D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
                          FANCHAR.IsUp χ a a' G U →
                            FANCHAR.IsDn χ a a' G D →
                              (∀ (m : ℝ), (FANCHAR.brM χ a a' G m).det = G.det * LinearMap.det (m • 1 - (U + D))) ∧
                                ∀ (z : ℂ),
                                  Module.End.HasEigenvalue (LinearMap.baseChange ℂ (U + D)) z →
                                    ‖z‖ ≤ 2 * Real.cos (Real.pi / (↑χ.order + 1))) ∧
        ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (U : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)) (D :
          Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
          FANCHAR.Lists χ a ∧
            FANCHAR.Lists χ a' ∧
              FANCHAR.IsWindow χ a a' G ∧
                FANCHAR.IsUp χ a a' G U ∧
                  FANCHAR.IsDn χ a a' G D ∧ (U + D).HasEigenvalue (2 * Real.cos (Real.pi / (↑χ.order + 1)))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.eA`](VERIFY-DEFINITIONS-2.md#def-fanchar-ea), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.eB`](VERIFY-DEFINITIONS-2.md#def-fanchar-eb), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`FANCHAR.brM`](VERIFY-DEFINITIONS-2.md#def-fanchar-brm), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Proposition_3_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanchar.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-7"></a>
**Lean theorem** `ClusterFan.Lemma_11_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_7 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Lemma_11_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

## Corollary 3.12

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-12). Status: formal proof.

<a id="thm-clusterfan-corollary-3-11-a"></a>
**Lean theorem** `ClusterFan.Corollary_3_11_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_3_11_a : FANTWO.UNIT_FANTWO
```

This is the same proposition as in `ClusterFan.Theorem_3_6_b`: [statement](#thm-clusterfan-theorem-3-6-b).

```text
'ClusterFan.Corollary_3_11_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fantwo.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-3-11-b"></a>
**Lean theorem** `ClusterFan.Corollary_3_11_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_3_11_b : FANDET.UNIT_FANDET
```

This is the same proposition as in `ClusterFan.Theorem_A`: [entry 1.6](VERIFY.md#entry-1-6).

```text
'ClusterFan.Corollary_3_11_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fandet.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.13 (time reversal)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-13). Status: formal proof.

Note: all m >= 1.

<a id="thm-clusterfan-reversal"></a>
**Lean theorem** `ClusterFan.Reversal` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Reversal : FANMREV.REV

def FANMREV.REV : Prop :=
∀ {B W : Type} [inst : Fintype B] [DecidableEq B] [inst_2 : Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (st : B → B),
      (∀ (i : B),
          ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
            -F16.simpleRoot (st i)) →
        ∀ (m : ℕ),
          1 ≤ m →
            ∀ (C D : Set (ℤ × B)),
              VIII11M.IsCl χ st m C →
                VIII11M.IsCl χ st m D →
                  VIII11M.Ml1 χ m C D →
                    (VIII11M.IsCl χ st m (VIII11M.br '' C) ∧
                        VIII11M.IsCl χ st m (VIII11M.br '' D) ∧ VIII11M.Ml1 χ m (VIII11M.br '' D) (VIII11M.br '' C)) ∧
                      (∀ (K : ℤ × B → ℤ × B → ℝ),
                          VIII11M.IsK χ m C D K →
                            VIII11M.IsG χ m (VIII11M.br '' D) (VIII11M.br '' C) fun (b a : ℤ × B) ↦
                              K (VIII11M.br b) (VIII11M.br a)) ∧
                        (∀ (G : ℤ × B → ℤ × B → ℝ),
                            VIII11M.IsG χ m C D G →
                              VIII11M.IsK χ m (VIII11M.br '' D) (VIII11M.br '' C) fun (a b : ℤ × B) ↦
                                G (VIII11M.br a) (VIII11M.br b)) ∧
                          (2 ≤ m →
                            ∀ (G K : ℤ × B → ℤ × B → ℝ),
                              VIII11M.IsG χ m C D G →
                                VIII11M.IsK χ m C D K →
                                  ∀ a ∈ C, (fun₀ | a => 1) = ∑ b ∈ VIII11M.Wn χ m D a.1, K b a • VIII11M.tb χ m C G b)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`VIII11M.Ml1`](VERIFY-DEFINITIONS-3.md#def-viii11m-ml1), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`VIII11M.tb`](VERIFY-DEFINITIONS-3.md#def-viii11m-tb), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.br`](VERIFY-DEFINITIONS-3.md#def-viii11m-br), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.IsK`](VERIFY-DEFINITIONS-3.md#def-viii11m-isk), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `1 ≤ m`, `VIII11M.IsCl χ st m C`, `VIII11M.IsCl χ st m D`, `VIII11M.Ml1 χ m C D`.

The proof is in `Library/Steps/Fanmrev.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 3.14

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-14). Status: formal proof.

Note: the coefficient -1 and the signs m_e >= 0 are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d and in Exchange_lemma.

<a id="thm-clusterfan-lemma-3-12-a"></a>
**Lean theorem** `ClusterFan.Lemma_3_12_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_12_a : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Lemma_3_12_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-3-12-b"></a>
**Lean theorem** `ClusterFan.Lemma_3_12_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_3_12_b : FANFLIP.UNIT_FANFLIP

def FANFLIP.UNIT_FANFLIP : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (b b' : B → B →₀ ℝ) (i0 : B),
      FANCHAR.Lists χ b →
        FANCHAR.Lists χ b' →
          (∀ (e : B), e ≠ i0 → b e = b' e) →
            b i0 ≠ b' i0 →
              ∀ (p q : ℤ),
                FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b' i0) q →
                  FANCHAR.time χ (b' i0) q < FANCHAR.time χ (b i0) p + (↑χ.order + 2) →
                    (2 ≤ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ∧
                        FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ≤ ↑χ.order) ∧
                      ∃ (m : ℝ) (m' : ℝ) (c : B → ℝ) (c' : B → ℝ) (n : B → ℤ) (n' : B → ℤ),
                        m < 0 ∧
                          m' < 0 ∧
                            c i0 = 0 ∧
                              c' i0 = 0 ∧
                                (∀ (e : B),
                                    c e ≠ 0 →
                                      FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b e) (n e) ∧
                                        FANCHAR.time χ (b e) (n e) ≤ FANCHAR.time χ (b' i0) q) ∧
                                  (∀ (e : B),
                                      c' e ≠ 0 →
                                        FANCHAR.time χ (b' i0) q ≤ FANCHAR.time χ (b e) (n' e) ∧
                                          FANCHAR.time χ (b e) (n' e) ≤ FANCHAR.time χ (b i0) (p + 1)) ∧
                                    FANCHAR.lft χ q (b' i0) =
                                        m • FANCHAR.lft χ p (b i0) + ∑ e : B, c e • FANCHAR.lft χ (n e) (b e) ∧
                                      FANCHAR.lft χ (p + 1) (b i0) =
                                          m' • FANCHAR.lft χ q (b' i0) + ∑ e : B, c' e • FANCHAR.lft χ (n' e) (b e) ∧
                                        ∀ (a : B → B →₀ ℝ) (G G' : Matrix B B ℝ),
                                          FANCHAR.Lists χ a →
                                            FANCHAR.IsWindow χ a b G →
                                              FANCHAR.IsWindow χ a b' G' →
                                                FANCHAR.eB χ a b' G' (i0, q) =
                                                    m • FANCHAR.eB χ a b G (i0, p) +
                                                      ∑ e : B, c e • FANCHAR.eB χ a b G (e, n e) ∨
                                                  FANCHAR.eB χ a b G (i0, p + 1) =
                                                    m' • FANCHAR.eB χ a b' G' (i0, q) +
                                                      ∑ e : B, c' e • FANCHAR.eB χ a b G (e, n' e)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.eB`](VERIFY-DEFINITIONS-2.md#def-fanchar-eb), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Lemma_3_12_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ b`, `FANCHAR.Lists χ b'`, `∀ (e : B), e ≠ i0 → b e = b' e`, `b i0 ≠ b' i0`, `FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b' i0) q`, `FANCHAR.time χ (b' i0) q < FANCHAR.time χ (b i0) p + (↑χ.order + 2)`.

The proof is in `Library/Steps/Fanflip.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-1-a"></a>
**Lean theorem** `ClusterFan.Lemma_10_1_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_1_a : FCJOINE.EXCHP

def FCJOINE.EXCHP : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ∀ (c c' : B → B →₀ ℝ) (k : B),
              CLJUMP.IsFlipAt χ c c' k →
                ∀ (x x' : ℤ × B),
                  VIII1STEP.IsLift χ (c k) x →
                    VIII1STEP.IsLift χ (c' k) x' →
                      x.1 < x'.1 →
                        x'.1 < x.1 + ↑χ.order + 2 →
                          (∀ (e : B), (FCJOINE.opn χ (c e) x.1 (x.1 + ↑χ.order + 2)).card ≤ 1) ∧
                            ∃ (m : B → ℝ) (m' : B → ℝ),
                              (∀ (e : B), e ≠ k → FCJOINE.opn χ (c e) x.1 x'.1 = ∅ → m e = 0) ∧
                                (∀ (e : B), e ≠ k → FCJOINE.opn χ (c e) x'.1 (x.1 + ↑χ.order + 2) = ∅ → m' e = 0) ∧
                                  FANPLACE.ll χ ω x + FANPLACE.ll χ ω x' =
                                      ∑ e ∈ Finset.univ.erase k,
                                        ∑ y ∈ FCJOINE.opn χ (c e) x.1 x'.1, m e • FANPLACE.ll χ ω y ∧
                                    FANPLACE.ll χ ω x' + FANPLACE.ll χ ω (x.1 + ↑χ.order + 2, st x.2) =
                                        ∑ e ∈ Finset.univ.erase k,
                                          ∑ y ∈ FCJOINE.opn χ (c e) x'.1 (x.1 + ↑χ.order + 2),
                                            m' e • FANPLACE.ll χ ω y ∧
                                      (∀ (e : B), e ≠ k → m e * m' e = 0) ∧
                                        FANPLACE.dd χ x + FANPLACE.dd χ x' =
                                            ∑ e ∈ Finset.univ.erase k,
                                              ∑ y ∈ FCJOINE.opn χ (c e) x.1 x'.1, m e • FANPLACE.dd χ y ∧
                                          FANPLACE.dd χ x' + FANPLACE.dd χ (x.1 + ↑χ.order + 2, st x.2) =
                                            ∑ e ∈ Finset.univ.erase k,
                                              ∑ y ∈ FCJOINE.opn χ (c e) x'.1 (x.1 + ↑χ.order + 2),
                                                m' e • FANPLACE.dd χ y
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FCJOINE.opn`](VERIFY-DEFINITIONS-2.md#def-fcjoine-opn), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_10_1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `CLJUMP.IsFlipAt χ c c' k`, `VIII1STEP.IsLift χ (c k) x`, `VIII1STEP.IsLift χ (c' k) x'`, `x.1 < x'.1`, `x'.1 < x.1 + ↑χ.order + 2`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-1-b"></a>
**Lean theorem** `ClusterFan.Lemma_10_1_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_1_b : VIII10A.UNIT_VIII10A

def VIII10A.UNIT_VIII10A : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (c c' : B → B →₀ ℝ) (k : B),
          CLJUMP.IsFlipAt χ c c' k →
            ∀ (p q : ℤ),
              FANCHAR.time χ (c k) p < FANCHAR.time χ (c' k) q →
                FANCHAR.time χ (c' k) q < FANCHAR.time χ (c k) p + ↑χ.order + 2 →
                  (∃! mm : (B → ℝ) × (B → ℝ), VIII10A.IsEx χ c c' k p q mm.1 mm.2) ∧
                    (∀ (e : B),
                        (VIII10A.lifts χ (c e) (FANCHAR.time χ (c k) p)
                            (FANCHAR.time χ (c k) (p + 1))).Subsingleton) ∧
                      ∀ (m m' : B → ℝ),
                        VIII10A.IsEx χ c c' k p q m m' →
                          (∀ (e : B), m e * m' e = 0) ∧
                            FANCHAR.lft χ p (c k) + FANCHAR.lft χ q (c' k) =
                                VIII10A.openSum χ c k m id (FANCHAR.time χ (c k) p) (FANCHAR.time χ (c' k) q) ∧
                              FANCHAR.lft χ q (c' k) + FANCHAR.lft χ (p + 1) (c k) =
                                VIII10A.openSum χ c k m' id (FANCHAR.time χ (c' k) q)
                                  (FANCHAR.time χ (c k) (p + 1))) ∧
        (∀ (c : B → B →₀ ℝ), FANCHAR.Lists χ c → ∃! G : B → VIII10A.Lbl cs → ℝ, VIII10A.IsG χ c G) ∧
          (∀ (c : B → B →₀ ℝ) (G : B → VIII10A.Lbl cs → ℝ),
              FANCHAR.Lists χ c → VIII10A.IsG χ c G → IsHomeomorph fun (φ : ↑(VIII10A.TT χ)) ↦ VIII10A.qC G ↑φ) ∧
            (∀ (c d : B → B →₀ ℝ) (G : B → VIII10A.Lbl cs → ℝ),
                FANCHAR.Lists χ c →
                  FANCHAR.Lists χ d →
                    VIII10A.IsG χ c G →
                      ∀ (i : B),
                        (∀ (b : VIII10A.Lbl cs), (∃ (j : B), d j = ↑b) → 0 ≤ G i b) ∨
                          ∀ (b : VIII10A.Lbl cs), (∃ (j : B), d j = ↑b) → G i b ≤ 0) ∧
              ∀ (c c' : B → B →₀ ℝ) (k : B),
                CLJUMP.IsFlipAt χ c c' k →
                  ∀ (p q : ℤ),
                    FANCHAR.time χ (c k) p < FANCHAR.time χ (c' k) q →
                      FANCHAR.time χ (c' k) q < FANCHAR.time χ (c k) p + ↑χ.order + 2 →
                        ∀ (m m' : B → ℝ) (G G' : B → VIII10A.Lbl cs → ℝ),
                          VIII10A.IsEx χ c c' k p q m m' →
                            VIII10A.IsG χ c G →
                              VIII10A.IsG χ c' G' →
                                ((∀ (e : B), 0 ≤ m e ∧ 0 ≤ m' e) ∧
                                    ∀ φ ∈ VIII10A.TT χ,
                                      VIII10A.qC G' φ k = -VIII10A.qC G φ k ∧
                                        ∀ (e : B),
                                          e ≠ k →
                                            (0 ≤ VIII10A.qC G φ k →
                                                VIII10A.qC G' φ e = VIII10A.qC G φ e + m' e * VIII10A.qC G φ k) ∧
                                              (VIII10A.qC G φ k ≤ 0 →
                                                VIII10A.qC G' φ e = VIII10A.qC G φ e + m e * VIII10A.qC G φ k)) ∧
                                  ∀ (d : B → B →₀ ℝ),
                                    FANCHAR.Lists χ d →
                                      (∃! r : W, FTCUT.IsTrans χ c d (FANCHAR.time χ (c k) p) r) ∧
                                        (∃! r' : W, FTCUT.IsTrans χ c' d (FANCHAR.time χ (c k) p) r') ∧
                                          ∀ (r r' : W),
                                            FTCUT.IsTrans χ c d (FANCHAR.time χ (c k) p) r →
                                              FTCUT.IsTrans χ c' d (FANCHAR.time χ (c k) p) r' →
                                                ∀ φ ∈ VIII10A.TTD χ d,
                                                  (0 < VIII10A.qC G φ k →
                                                      ∃ (t : W),
                                                        CLSTAB.IsRefl cs t (FANCHAR.lft χ p (c k)) ∧ r' = t * r) ∧
                                                    (VIII10A.qC G φ k < 0 → r' = r)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII10A.openSum`](VERIFY-DEFINITIONS-3.md#def-viii10a-opensum), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`VIII10A.IsG`](VERIFY-DEFINITIONS.md#def-viii10a-isg), [`VIII10A.qC`](VERIFY-DEFINITIONS.md#def-viii10a-qc), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.IsEx`](VERIFY-DEFINITIONS-3.md#def-viii10a-isex), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`CLSTAB.IsRefl`](VERIFY-DEFINITIONS-2.md#def-clstab-isrefl), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FTCUT.IsTrans`](VERIFY-DEFINITIONS-2.md#def-ftcut-istrans), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl), [`VIII10A.TTD`](VERIFY-DEFINITIONS-3.md#def-viii10a-ttd), [`VIII10A.lifts`](VERIFY-DEFINITIONS-3.md#def-viii10a-lifts), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_10_1_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Viii10a.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-1-c"></a>
**Lean theorem** `ClusterFan.Lemma_10_1_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_1_c : VIII10B.UNIT_VIII10B

def VIII10B.UNIT_VIII10B : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (a : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            ∀ (b : ↥(F16.aPos cs)) (r : ℤ) (n : B → ℤ),
              (∀ (i : B),
                  FANCHAR.time χ (↑b) r - ↑χ.order ≤ FANCHAR.time χ (a i) (n i) ∧
                    FANCHAR.time χ (a i) (n i) ≤ FANCHAR.time χ (↑b) r + 1) →
                ∀ (g : B → ℝ),
                  FANCHAR.lft χ r ↑b = ∑ i : B, g i • FANCHAR.lft χ (n i) (a i) ↔
                    g = fun (i : B) ↦ VIII10B.Gab χ a i b) ∧
        (∀ (a : B → B →₀ ℝ),
            FANCHAR.Lists χ a →
              (∃! X : Matrix B B ℝ, VIII10B.IsExMat χ a X) ∧
                ∀ (k : B),
                  (∃! a' : B → B →₀ ℝ, CLJUMP.IsFlipAt χ a a' k) ∧
                    ∀ (a' : B → B →₀ ℝ),
                      CLJUMP.IsFlipAt χ a a' k →
                        (∃ (p : ℤ) (q : ℤ), VIII10B.IsLifts χ a a' k p q) ∧
                          ∀ (p q : ℤ),
                            VIII10B.IsLifts χ a a' k p q →
                              ∃! mm : (B → ℝ) × (B → ℝ), VIII10B.IsExch χ a a' k p q mm.1 mm.2) ∧
          (∀ (a : B → B →₀ ℝ) (e : B ≃ B),
              FANCHAR.Lists χ a →
                (∀ (X : Matrix B B ℝ), VIII10B.IsExMat χ a X → VIII10B.IsExMat χ (a ∘ ⇑e) (X.submatrix ⇑e ⇑e)) ∧
                  ∀ (φ : VIII10B.TT χ) (i : B), VIII10B.qC χ (a ∘ ⇑e) φ i = VIII10B.qC χ a φ (e i)) ∧
            (∀ (a : B → B →₀ ℝ) (X : Matrix B B ℝ),
                FANCHAR.Lists χ a →
                  VIII10B.IsExMat χ a X →
                    (∀ (i j : B), X i j = -X j i) ∧
                      (∀ (a' : B → B →₀ ℝ) (k : B) (p q : ℤ) (m m' : B → ℝ),
                          CLJUMP.IsFlipAt χ a a' k →
                            VIII10B.IsLifts χ a a' k p q →
                              VIII10B.IsExch χ a a' k p q m m' →
                                ∀ (e : B), e ≠ k → m' e = max (X k e) 0 ∧ m e = max (-X k e) 0) ∧
                        ∀ (a' : B → B →₀ ℝ) (k : B) (X' : Matrix B B ℝ),
                          CLJUMP.IsFlipAt χ a a' k →
                            VIII10B.IsExMat χ a' X' →
                              ∀ (i j : B),
                                X' i j =
                                  if k = i ∨ k = j then -X i j
                                  else
                                    if 0 ≤ X i k ∧ 0 ≤ X k j then X i j + X i k * X k j
                                    else if X i k ≤ 0 ∧ X k j ≤ 0 then X i j - X i k * X k j else X i j) ∧
              (FANCHAR.Lists χ (VIII10B.OO B) ∧
                  ∀ (X : Matrix B B ℝ),
                    VIII10B.IsExMat χ (VIII10B.OO B) X →
                      (∀ (i k : B),
                          χ.colour i = false →
                            χ.colour k = true →
                              X i k = 2 * Real.cos (Real.pi / ↑(M.M i k)) ∧
                                X k i = -(2 * Real.cos (Real.pi / ↑(M.M i k)))) ∧
                        ∀ (i j : B), χ.colour i = χ.colour j → X i j = 0) ∧
                (∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (X : Matrix B B ℝ),
                    VIII10B.IsExMat χ (VIII10B.OO B) X →
                      (∀ (i j : B), A.v s₀ (e i) (e j) = X i j) →
                        ∃ (Θ : VIII10B.TT χ ≃ₜ A.X),
                          (∀ (φ : VIII10B.TT χ) (i : B), ↑(Θ φ) s₀ (e i) = VIII10B.qC χ (VIII10B.OO B) φ i) ∧
                            ∀ (φ ψ : VIII10B.TT χ),
                              (Θ φ, Θ ψ) ∈ A.S ↔
                                ∃ (a : B → B →₀ ℝ),
                                  FANCHAR.Lists χ a ∧
                                    ∀ (i : B),
                                      0 < VIII10B.qC χ a ψ i ∨ VIII10B.qC χ a ψ i = 0 ∧ 0 < VIII10B.qC χ a φ i) ∧
                  ∃ (A : CLCHART.TropAtlas) (cl : A.V ≃ { C : Finset (B →₀ ℝ) // F74.IsCluster χ C }) (lab :
                    (s : A.V) → A.I s ≃ ↥↑(cl s)),
                    ∀ (s : A.V) (a : B → B →₀ ℝ) (f : B ≃ A.I s),
                      FANCHAR.Lists χ a →
                        (∀ (i : B), ↑((lab s) (f i)) = a i) →
                          (∀ (X : Matrix B B ℝ), VIII10B.IsExMat χ a X → ∀ (i j : B), A.v s (f i) (f j) = X i j) ∧
                            (∀ (a' : B → B →₀ ℝ) (k : B),
                                CLJUMP.IsFlipAt χ a a' k →
                                  ↑(cl (A.tgt s (f k))) = Finset.image a' Finset.univ ∧
                                    ∀ (i : B), ↑((lab (A.tgt s (f k))) ((A.ρ s (f k)) (f i))) = a' i) ∧
                              ∀ (t : A.V) (a' : B → B →₀ ℝ) (f' : B ≃ A.I t),
                                FANCHAR.Lists χ a' →
                                  (∀ (i : B), ↑((lab t) (f' i)) = a' i) →
                                    ∀ (φ : VIII10B.TT χ) (i : B),
                                      A.φ s t (fun (x : A.I s) ↦ VIII10B.qC χ a φ (f.symm x)) (f' i) =
                                        VIII10B.qC χ a' φ i
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`VIII10B.IsExch`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexch), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster), [`VIII10B.TT`](VERIFY-DEFINITIONS-3.md#def-viii10b-tt), [`VIII10B.IsLifts`](VERIFY-DEFINITIONS-3.md#def-viii10b-islifts), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10B.OO`](VERIFY-DEFINITIONS-3.md#def-viii10b-oo), [`VIII10B.Gab`](VERIFY-DEFINITIONS-3.md#def-viii10b-gab), [`VIII10B.qC`](VERIFY-DEFINITIONS-3.md#def-viii10b-qc), [`VIII10B.instTopologicalSpaceTT`](VERIFY-DEFINITIONS-3.md#def-viii10b-insttopologicalspacett), [`VIII10B.IsExMat`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexmat), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_10_1_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Viii10b.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-10-1-d"></a>
**Lean theorem** `ClusterFan.Lemma_10_1_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_10_1_d : FLISO6.UNIT_FLISO6

def FLISO6.UNIT_FLISO6 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs),
  FLISO6.S_cover cs χ ∧
    FLISO6.S_atlas cs χ ∧
      FLISO6.S_zC cs χ ∧
        FLISO6.S_flatmap cs hM χ ∧
          FLISO6.S_W cs χ ∧
            FLISO6.S_places cs χ ∧
              FLISO6.S_inverse cs χ ∧
                FLISO6.S_exmat cs χ ∧
                  FLISO6.S_charts6 cs ∧
                    FLISO6.S_germ cs χ ∧
                      FLISO6.S_supp cs χ ∧ FLISO6.S_domains cs χ ∧ FLISO6.S_example cs χ ∧ FLISO6.S_numbers cs χ
```

Definitions of the project: [`FLISO6.S_places`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-places), [`FLISO6.S_exmat`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-exmat), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FLISO6.S_flatmap`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-flatmap), [`FLISO6.S_supp`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-supp), [`FLISO6.S_domains`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-domains), [`FLISO6.S_inverse`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-inverse), [`FLISO6.S_germ`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-germ), [`FLISO6.S_charts6`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-charts6), [`FLISO6.S_numbers`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-numbers), [`FLISO6.S_example`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-example), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FLISO6.S_zC`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-zc), [`FLISO6.S_cover`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-cover), [`FLISO6.S_W`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-w), [`FLISO6.S_atlas`](VERIFY-DEFINITIONS-2.md#def-fliso6-s-atlas).

```text
'ClusterFan.Lemma_10_1_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fliso6.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Exchange_lemma`: [statement](#thm-clusterfan-exchange-lemma).

## Proposition 3.15

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-15). Status: formal proof.

Note: the coefficient -1 and the signs are in Lemma_10_1_a, Lemma_10_1_b, Lemma_10_1_c and Lemma_10_1_d.

<a id="thm-clusterfan-proposition-3-13"></a>
**Lean theorem** `ClusterFan.Proposition_3_13` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_3_13 : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Proposition_3_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Lemma_10_1_a`: [statement](#thm-clusterfan-lemma-10-1-a).

- `ClusterFan.Lemma_10_1_b`: [statement](#thm-clusterfan-lemma-10-1-b).

- `ClusterFan.Lemma_10_1_c`: [statement](#thm-clusterfan-lemma-10-1-c).

- `ClusterFan.Lemma_10_1_d`: [statement](#thm-clusterfan-lemma-10-1-d).

## Theorem 3.16

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-3-16). Status: formal proof.

<a id="thm-clusterfan-theorem-3-14"></a>
**Lean theorem** `ClusterFan.Theorem_3_14` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_3_14 : FANDET.UNIT_FANDET
```

This is the same proposition as in `ClusterFan.Theorem_A`: [entry 1.6](VERIFY.md#entry-1-6).

```text
'ClusterFan.Theorem_3_14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fandet.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-1). Status: formal proof.

<a id="thm-clusterfan-lemma-4-1-a"></a>
**Lean theorem** `ClusterFan.Lemma_4_1_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_1_a : FANPLACE.CANON

def FANPLACE.CANON : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s : ℤ) (v : B →₀ ℝ),
          (∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
              FANPLACE.Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • FANPLACE.dd χ z) ∧
            ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
              FANPLACE.Fam χ ω (s - 1) Z →
                (∀ z ∈ Z, 0 < e z) →
                  v = ∑ z ∈ Z, e z • FANPLACE.dd χ z →
                    FANPLACE.Nonneg χ ω s v →
                      (∀ z ∈ Z, s ≤ z.1 ∧ z.1 ≤ s + ↑χ.order - 1) ∧
                        (FANPLACE.Nonneg χ ω (s + 1) v →
                          (∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ s + ↑χ.order - 1) ∧ FANPLACE.Fam χ ω s Z)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.Nonneg`](VERIFY-DEFINITIONS-2.md#def-fanplace-nonneg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_4_1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`.

The proof is in `Library/Steps/Fanplace.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-4-1-b"></a>
**Lean theorem** `ClusterFan.Lemma_4_1_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_1_b : FANCONE.UNIQUE

def FANCONE.UNIQUE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s : ℤ) (v : B →₀ ℝ) (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ),
          FANCONE.Can χ ω s v Z e → FANCONE.Can χ ω s v Z' e' → Z = Z' ∧ ∀ z ∈ Z, e z = e' z
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCONE.Can`](VERIFY-DEFINITIONS-2.md#def-fancone-can).

```text
'ClusterFan.Lemma_4_1_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCONE.Can χ ω s v Z e`, `FANCONE.Can χ ω s v Z' e'`.

The proof is in `Library/Steps/Fancone.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-2). Status: formal proof.

<a id="thm-clusterfan-lemma-4-2"></a>
**Lean theorem** `ClusterFan.Lemma_4_2` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_2 : FANCONE.SUBLINEAR

def FANCONE.SUBLINEAR : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s : ℤ) (y : ℤ × B),
          FANPLACE.Pl χ y →
            s + 1 ≤ y.1 →
              y.1 ≤ s + ↑χ.order + 1 →
                ∀ (ε : ℝ),
                  ε = 1 ∨ ε = -1 →
                    ∀ (v : B →₀ ℝ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                      FANPLACE.Nonneg χ ω s v →
                        FANCONE.Can χ ω s v Z e →
                          (∀ (r : ℝ) (Z₁ : Finset (ℤ × B)) (e₁ : ℤ × B → ℝ),
                              0 ≤ r →
                                FANCONE.Can χ ω s (r • v) Z₁ e₁ →
                                  FANCONE.Nn χ ω ε y Z₁ e₁ = r * FANCONE.Nn χ ω ε y Z e) ∧
                            ∀ (v' : B →₀ ℝ) (Z' : Finset (ℤ × B)) (e' : ℤ × B → ℝ),
                              FANPLACE.Nonneg χ ω s v' →
                                FANCONE.Can χ ω s v' Z' e' →
                                  ∀ (Z₂ : Finset (ℤ × B)) (e₂ : ℤ × B → ℝ),
                                    FANCONE.Can χ ω s (v + v') Z₂ e₂ →
                                      FANCONE.Nn χ ω ε y Z₂ e₂ ≤ FANCONE.Nn χ ω ε y Z e + FANCONE.Nn χ ω ε y Z' e'
```

Definitions of the project: [`FANCONE.Nn`](VERIFY-DEFINITIONS-2.md#def-fancone-nn), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.Nonneg`](VERIFY-DEFINITIONS-2.md#def-fanplace-nonneg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCONE.Can`](VERIFY-DEFINITIONS-2.md#def-fancone-can), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANPLACE.Pl χ y`, `s + 1 ≤ y.1`, `y.1 ≤ s + ↑χ.order + 1`, `ε = 1 ∨ ε = -1`, `FANPLACE.Nonneg χ ω s v`, `FANCONE.Can χ ω s v Z e`.

The proof is in `Library/Steps/Fancone.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 4.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-3). Status: formal proof.

<a id="thm-clusterfan-lemma-11-9"></a>
**Lean theorem** `ClusterFan.Lemma_11_9` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_9 : VIII11C.UNIT_VIII11C

def VIII11C.UNIT_VIII11C : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ∀ (m : ℕ),
              2 ≤ m →
                VIII11C.PIECES χ ω ∧
                  (∀ (C D : Set (ℤ × B)) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                      VIII11C.LkP χ ω st m C D A A' →
                        VIII11C.CUTS χ ω m C D ∧
                          VIII11C.MX χ ω st m C D ∧
                            VIII11C.MCONES χ ω st m C D ∧ VIII11C.MSPAN χ ω m C D ∧ VIII11C.MCONTRACT χ ω m C D) ∧
                    VIII11C.WEIGHTS χ ω ∧
                      VIII11C.MMONO χ ω ∧
                        VIII11C.MNEXT χ ω st m ∧
                          VIII11C.MRAYS χ ω st m ∧
                            VIII11C.MWALLS χ ω st m ∧ VIII11C.MORTH χ ω st ∧ VIII11C.MSTAR χ ω st m
```

Definitions of the project: [`VIII11C.MCONTRACT`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcontract), [`VIII11C.MWALLS`](VERIFY-DEFINITIONS-3.md#def-viii11c-mwalls), [`VIII11C.MSTAR`](VERIFY-DEFINITIONS-3.md#def-viii11c-mstar), [`VIII11C.MNEXT`](VERIFY-DEFINITIONS-3.md#def-viii11c-mnext), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII11C.MX`](VERIFY-DEFINITIONS-3.md#def-viii11c-mx), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`VIII11C.MSPAN`](VERIFY-DEFINITIONS-3.md#def-viii11c-mspan), [`VIII11C.MMONO`](VERIFY-DEFINITIONS-3.md#def-viii11c-mmono), [`VIII11C.LkP`](VERIFY-DEFINITIONS-3.md#def-viii11c-lkp), [`VIII11C.MORTH`](VERIFY-DEFINITIONS-3.md#def-viii11c-morth), [`VIII11C.PIECES`](VERIFY-DEFINITIONS-3.md#def-viii11c-pieces), [`VIII11C.WEIGHTS`](VERIFY-DEFINITIONS-3.md#def-viii11c-weights), [`VIII11C.MRAYS`](VERIFY-DEFINITIONS-3.md#def-viii11c-mrays), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.MCONES`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcones), [`VIII11C.CUTS`](VERIFY-DEFINITIONS-3.md#def-viii11c-cuts), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

```text
'ClusterFan.Lemma_11_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 4.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-4). Status: formal proof.

Note: m = 1: first equation, Proposition_4_3_a, Proposition_4_3_b and Proposition_4_3_c; m >= 2: both equations for all pairs with condition (1), Characteristic_polynomial_m; second equation for every q and every m >= 1, with the printed proof: clause (1) of Printed_steps_of_Sections_4_and_5.

<a id="thm-clusterfan-proposition-4-3-a"></a>
**Lean theorem** `ClusterFan.Proposition_4_3_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_3_a : FCJOINE.CHAR

def FCJOINE.CHAR : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          (∃! G : Matrix B B ℝ, FANCHAR.IsWindow χ a a' G) ∧
            ∀ (G : Matrix B B ℝ),
              FANCHAR.IsWindow χ a a' G →
                G.det ≠ 0 ∧
                  (∃! T : Module.End ℝ (FANELEM.CutSum χ a a' G), FANELEM.IsShift χ a a' G T) ∧
                    ∀ (T : Module.End ℝ (FANELEM.CutSum χ a a' G)),
                      FANELEM.IsShift χ a a' G T →
                        ∃ (x : Module.Finite ℝ (FANELEM.Quo χ a a' G T)),
                          (∃! X : Module.End ℝ (FANELEM.Quo χ a a' G T), FCJOINE.IsMo χ a a' G T X) ∧
                            ∀ (X : Module.End ℝ (FANELEM.Quo χ a a' G T)),
                              FCJOINE.IsMo χ a a' G T X →
                                (Matrix.of fun (i j : B) ↦
                                        Polynomial.Chebyshev.S ℝ (FANCHAR.Eab χ a a' i j - 1) *
                                          Polynomial.C (G i j)).det =
                                    Polynomial.C G.det * LinearMap.charpoly X ∧
                                  (∀ (m : ℝ), (FANCHAR.brM χ a a' G m).det = G.det * LinearMap.det (m • 1 - X)) ∧
                                    (∀ (θ : ℝ),
                                        Real.sin θ ≠ 0 →
                                          (Matrix.of fun (i j : B) ↦
                                                  Real.sin (θ * ↑(FANCHAR.Eab χ a a' i j)) / Real.sin θ * G i j).det =
                                              G.det * LinearMap.det ((2 * Real.cos θ) • 1 - X) ∧
                                            (Matrix.of fun (i j : B) ↦
                                                  Real.sin (θ * ↑(FANCHAR.Eab χ a a' i j)) * G i j).det =
                                              Real.sin θ ^ Fintype.card B * G.det *
                                                LinearMap.det ((2 * Real.cos θ) • 1 - X)) ∧
                                      ∀ (z : ℂ),
                                        Module.End.HasEigenvalue (LinearMap.baseChange ℂ X) z →
                                          ‖z‖ ≤ 2 * Real.cos (Real.pi / (↑χ.order + 1))
```

Definitions of the project: [`FCJOINE.IsMo`](VERIFY-DEFINITIONS-2.md#def-fcjoine-ismo), [`FANELEM.Quo`](VERIFY-DEFINITIONS-2.md#def-fanelem-quo), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANELEM.IsShift`](VERIFY-DEFINITIONS-2.md#def-fanelem-isshift), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANCHAR.brM`](VERIFY-DEFINITIONS-2.md#def-fanchar-brm), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Proposition_4_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-4-3-b"></a>
**Lean theorem** `ClusterFan.Proposition_4_3_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_3_b : FANCHAR.UNIT_FANCHAR
```

This is the same proposition as in `ClusterFan.Proposition_3_10`: [statement](#thm-clusterfan-proposition-3-10).

```text
'ClusterFan.Proposition_4_3_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanchar.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-4-3-c"></a>
**Lean theorem** `ClusterFan.Proposition_4_3_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_3_c : FANELEM.UNIT_FANELEM

def FANELEM.UNIT_FANELEM : Prop :=
FANELEM.TREE ∧ FANELEM.WORDS ∧ FANELEM.FINCUT ∧ FANELEM.QUOT ∧ FANELEM.GRAM ∧ FANELEM.ORBIT
```

Definitions of the project: [`FANELEM.GRAM`](VERIFY-DEFINITIONS-2.md#def-fanelem-gram), [`FANELEM.FINCUT`](VERIFY-DEFINITIONS-2.md#def-fanelem-fincut), [`FANELEM.QUOT`](VERIFY-DEFINITIONS-2.md#def-fanelem-quot), [`FANELEM.WORDS`](VERIFY-DEFINITIONS-2.md#def-fanelem-words), [`FANELEM.TREE`](VERIFY-DEFINITIONS-2.md#def-fanelem-tree).

```text
'ClusterFan.Proposition_4_3_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fanelem.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-11-8"></a>
**Lean theorem** `ClusterFan.Proposition_11_8` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_8 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Proposition_11_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-characteristic-polynomial-m"></a>
**Lean theorem** `ClusterFan.Characteristic_polynomial_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Characteristic_polynomial_m : FANPHASE.UNIT_CHARCL

def FANPHASE.UNIT_CHARCL : Prop :=
(∀ (z : ℝ) (k : ℤ),
    z ≠ 0 → Polynomial.eval (z + z⁻¹) (Polynomial.Chebyshev.S ℝ (k - 1)) * (z - z⁻¹) = z ^ k - z ^ (-k)) ∧
  ∀ {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        2 ≤ m →
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              ∀ (C D : Set (ℤ × B)),
                VIII11M.IsCl χ st m C →
                  VIII11M.IsCl χ st m D →
                    VIII11M.Ml1 χ m C D →
                      ∀ (G : ℤ × B → ℤ × B → ℝ),
                        VIII11M.IsG χ m C D G →
                          ∀ (x z : B → ℤ × B),
                            VIII11M.Enu χ st m C x →
                              VIII11M.Enu χ st m D z →
                                (∀ (s : ℤ),
                                    ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w : ℤ × B →₀ ℝ, VIII11M.IsPr χ m C D G s u w) ∧
                                  Module.Finite ℝ (VIII11M.CutQ χ st m C D G) ∧
                                    (∃! U : Module.End ℝ (VIII11M.CutQ χ st m C D G), VIII11M.IsUpp χ st m C D G U) ∧
                                      (∃! D' : Module.End ℝ (VIII11M.CutQ χ st m C D G),
                                          VIII11M.IsDnn χ st m C D G D') ∧
                                        ∀ (U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)),
                                          VIII11M.IsUpp χ st m C D G U →
                                            VIII11M.IsDnn χ st m C D G D' →
                                              ∀ (q μ : ℝ),
                                                (Matrix.of fun (i j : B) ↦
                                                      (Polynomial.eval μ
                                                            (Polynomial.Chebyshev.S ℝ
                                                              (VIII11M.Eab χ st m (x i) (z j) - 1)) +
                                                          q *
                                                            Polynomial.eval μ
                                                              (Polynomial.Chebyshev.S ℝ
                                                                (VIII11M.Eab χ st m (x i) (z j) - 1 - 1))) *
                                                        VIII11M.Gm χ st m G x z i j).det =
                                                  (VIII11M.Gm χ st m G x z).det *
                                                    LinearMap.det ((μ + q) • 1 - U - D' - q • (U * D'))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.IsDnn`](VERIFY-DEFINITIONS-3.md#def-viii11m-isdnn), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.Ml1`](VERIFY-DEFINITIONS-3.md#def-viii11m-ml1), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut), [`VIII11M.IsPr`](VERIFY-DEFINITIONS-3.md#def-viii11m-ispr), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`VIII11M.IsUpp`](VERIFY-DEFINITIONS-3.md#def-viii11m-isupp), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Characteristic_polynomial_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/FanPhaseB.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

<a id="thm-clusterfan-printed-steps-of-sections-4-and-5"></a>
**Lean theorem** `ClusterFan.Printed_steps_of_Sections_4_and_5` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Printed_steps_of_Sections_4_and_5 : PRINTSTEPS.UNIT_PRINTSTEPS

def PRINTSTEPS.UNIT_PRINTSTEPS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ((∀ (C : Set (ℤ × B)), VIII11M.IsCl χ st 1 C ↔ ∃ (a : B → B →₀ ℝ), FANCHAR.Lists χ a ∧ C = MLWEAK.Lfs χ a) ∧
                ∀ (C D : Set (ℤ × B)), VIII11M.IsCl χ st 1 C → VIII11M.IsCl χ st 1 D → VIII11M.Ml1 χ 1 C D) ∧
              ∀ (m : ℕ),
                1 ≤ m →
                  (∀ (C D : Set (ℤ × B)),
                      VIII11M.IsCl χ st m C →
                        VIII11M.IsCl χ st m D →
                          VIII11M.Ml1 χ m C D →
                            (∃ (G : ℤ × B → ℤ × B → ℝ), VIII11M.IsG χ m C D G) ∧
                              (∀ (G : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B),
                                  VIII11M.IsG χ m C D G →
                                    VIII11M.Enu χ st m C x →
                                      VIII11M.Enu χ st m D z →
                                        (∀ (s : ℤ),
                                            ∀ u ∈ Finsupp.supported ℝ ℝ C,
                                              ∃! w : ℤ × B →₀ ℝ, VIII11M.IsPr χ m C D G s u w) ∧
                                          Module.Finite ℝ (VIII11M.CutQ χ st m C D G) ∧
                                            (∃! U : Module.End ℝ (VIII11M.CutQ χ st m C D G),
                                                VIII11M.IsUpp χ st m C D G U) ∧
                                              (∃! D' : Module.End ℝ (VIII11M.CutQ χ st m C D G),
                                                  VIII11M.IsDnn χ st m C D G D') ∧
                                                ∀ (U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)),
                                                  VIII11M.IsUpp χ st m C D G U →
                                                    VIII11M.IsDnn χ st m C D G D' →
                                                      ∀ (q μ : ℝ),
                                                        (Matrix.of fun (i j : B) =>
                                                              (Polynomial.eval μ
                                                                    (Polynomial.Chebyshev.S ℝ
                                                                      (VIII11M.Eab χ st m (x i) (z j) - 1)) +
                                                                  q *
                                                                    Polynomial.eval μ
                                                                      (Polynomial.Chebyshev.S ℝ
                                                                        (VIII11M.Eab χ st m (x i) (z j) - 1 - 1))) *
                                                                VIII11M.Gm χ st m G x z i j).det =
                                                          (VIII11M.Gm χ st m G x z).det *
                                                            LinearMap.det ((μ + q) • 1 - U - D' - q • (U * D'))) ∧
                                VIII11C.CUTS χ ω m C D ∧
                                  VIII11C.MX χ ω st m C D ∧ VIII11C.MCONES χ ω st m C D ∧ VIII11C.MSPAN χ ω m C D) ∧
                    VIII11M.S116 cs χ st m
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`MLWEAK.Lfs`](VERIFY-DEFINITIONS-3.md#def-mlweak-lfs), [`VIII11M.Ml1`](VERIFY-DEFINITIONS-3.md#def-viii11m-ml1), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.IsPr`](VERIFY-DEFINITIONS-3.md#def-viii11m-ispr), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.IsUpp`](VERIFY-DEFINITIONS-3.md#def-viii11m-isupp), [`VIII11M.IsDnn`](VERIFY-DEFINITIONS-3.md#def-viii11m-isdnn), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11C.CUTS`](VERIFY-DEFINITIONS-3.md#def-viii11c-cuts), [`VIII11C.MX`](VERIFY-DEFINITIONS-3.md#def-viii11c-mx), [`VIII11C.MCONES`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcones), [`VIII11C.MSPAN`](VERIFY-DEFINITIONS-3.md#def-viii11c-mspan), [`VIII11M.S116`](VERIFY-DEFINITIONS-3.md#def-viii11m-s116).

```text
'ClusterFan.Printed_steps_of_Sections_4_and_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintSteps.lean`, with a hand proof and a fidelity statement in the comments.

## Definition 4.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-5). Status: definition, nothing to prove.

Note: definition; clause BRIDGE of Cut_spaces_m shows that the forms for m = 1 and for m >= 2 agree at m = 1.

<a id="thm-clusterfan-definition-11-10"></a>
**Lean theorem** `ClusterFan.Definition_11_10` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Definition_11_10 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Definition_11_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

## Lemma 4.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-6). Status: formal proof.

Note: m = 1: Lemma_4_6 and Lemma_4_7_a, Lemma_4_7_b and Lemma_4_7_c for (1) and (2); m >= 2: clause CUTW of Cut_spaces_m; all three parts for every m >= 1: clause (2) of Printed_steps_of_Sections_4_and_5.

<a id="thm-clusterfan-lemma-4-6"></a>
**Lean theorem** `ClusterFan.Lemma_4_6` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_6 : FANCUTS.XINV

def FANCUTS.XINV : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              ∀ (G : Matrix B B ℝ),
                FANCHAR.IsWindow χ a a' G →
                  ∀ (s : ℤ) (x : ℤ × B),
                    FANCONE.Xs χ ω a a' s x →
                      ∃ w ∈ FANCHAR.cut χ a a' G s,
                        (FANCUTS.rhoV χ a) w = FANPLACE.dd χ x ∧
                          ∀ (g : B → ℝ) (N : B → ℤ),
                            (∀ (j : B),
                                g j ≠ 0 →
                                  s ≤ FANCHAR.time χ (a' j) (N j) ∧ FANCHAR.time χ (a' j) (N j) ≤ s + ↑χ.order) →
                              FANPLACE.dd χ x =
                                  ∑ j : B,
                                    g j •
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                        (FANCHAR.lft χ (N j) (a' j)) →
                                w = ∑ j : B, g j • FANCHAR.eB χ a a' G (j, N j)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCUTS.rhoV`](VERIFY-DEFINITIONS-2.md#def-fancuts-rhov), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.eB`](VERIFY-DEFINITIONS-2.md#def-fanchar-eb), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Lemma_4_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`, `FANCONE.Xs χ ω a a' s x`.

The proof is in `Library/Steps/Fancuts.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-4-7-a"></a>
**Lean theorem** `ClusterFan.Lemma_4_7_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_7_a : FCJOINE.CUTOPS

def FCJOINE.CUTOPS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              ∀ (G : Matrix B B ℝ),
                FANCHAR.IsWindow χ a a' G →
                  ∀ (s : ℤ),
                    ((∀ (v : B →₀ ℝ),
                          FANCONE.Ks χ ω a a' s v →
                            ∃! w : FANCHAR.HH B, w ∈ FANCHAR.cut χ a a' G s ∧ (FANCUTS.rhoV χ a) w = v) ∧
                        FANCHAR.cut χ a a' G s =
                          Submodule.span ℝ
                            {w : FANCHAR.HH B |
                              w ∈ FANCHAR.cut χ a a' G s ∧ FANCONE.Ks χ ω a a' s ((FANCUTS.rhoV χ a) w)}) ∧
                      (∀ (x : ℤ × B),
                          FANCONE.Xs χ ω a a' s x →
                            ∃! w : FANCHAR.HH B,
                              w ∈ FANCHAR.cut χ a a' G s ∧ (FANCUTS.rhoV χ a) w = FANPLACE.dd χ x) ∧
                        (∀ w ∈ FANCHAR.cut χ a a' G s,
                            (∃! u : FANCHAR.HH B, FCJOINE.IsPrj χ a a' G (s + 1) w u) ∧
                              ∃! v : FANCHAR.HH B, FCJOINE.IsPrj χ a a' G (s - 1) w v) ∧
                          ∀ w ∈ FANCHAR.cut χ a a' G s,
                            ∀ (u v : FANCHAR.HH B),
                              FCJOINE.IsPrj χ a a' G (s + 1) w u →
                                FCJOINE.IsPrj χ a a' G (s - 1) w v →
                                  ((∀ (y : ℤ × B),
                                        FANPLACE.Pl χ y →
                                          (y.1 = s + 1 →
                                              FANPLACE.ip M ((FANCUTS.rhoV χ a) u) (FANPLACE.ll χ ω y) =
                                                FANPLACE.ip M ((FANCUTS.rhoV χ a) w) (FANPLACE.ll χ ω y)) ∧
                                            (y.1 = s →
                                              (FANCONE.Lif χ a' y →
                                                  FANPLACE.ip M ((FANCUTS.rhoV χ a) u)
                                                      (FANPLACE.ll χ ω (y.1 + 2, y.2)) =
                                                    0) ∧
                                                (¬FANCONE.Lif χ a' y →
                                                  FANPLACE.ip M ((FANCUTS.rhoV χ a) u)
                                                      (FANPLACE.ll χ ω (y.1 + 2, y.2)) =
                                                    FANPLACE.ip M ((FANCUTS.rhoV χ a) w)
                                                      (FANPLACE.ll χ ω (y.1 + 2, y.2))))) ∧
                                      ∀ (y : ℤ × B),
                                        FANPLACE.Pl χ y →
                                          (y.1 = s →
                                              FANPLACE.ip M ((FANCUTS.rhoV χ a) v) (FANPLACE.ll χ ω y) =
                                                FANPLACE.ip M ((FANCUTS.rhoV χ a) w) (FANPLACE.ll χ ω y)) ∧
                                            (y.1 = s - 1 →
                                              (FANCONE.Lif χ a y →
                                                  FANPLACE.ip M ((FANCUTS.rhoV χ a) v) (FANPLACE.ll χ ω y) = 0) ∧
                                                (¬FANCONE.Lif χ a y →
                                                  FANPLACE.ip M ((FANCUTS.rhoV χ a) v) (FANPLACE.ll χ ω y) =
                                                    FANPLACE.ip M ((FANCUTS.rhoV χ a) w) (FANPLACE.ll χ ω y)))) ∧
                                    (∀ (x : ℤ × B),
                                        FANCONE.Xs χ ω a a' s x →
                                          (FANCUTS.rhoV χ a) w = FANPLACE.dd χ x →
                                            (x.1 = s → FANCONE.Lif χ a' x ∧ u = 0) ∧
                                              (x.1 = s + ↑χ.order - 1 → v = 0)) ∧
                                      (FANCONE.Ks χ ω a a' s ((FANCUTS.rhoV χ a) w) →
                                        (FANCONE.Ks χ ω a a' (s + 1) ((FANCUTS.rhoV χ a) u) ∧
                                            FANCONE.Ks χ ω a a' (s - 1) ((FANCUTS.rhoV χ a) v)) ∧
                                          ∀ (p : B → ℝ),
                                            (∀ (i : B), 0 < p i) →
                                              (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / ↑χ.order)) • p →
                                                FANWEIGHT.Wt χ p (s + 1) ((FANCUTS.rhoV χ a) u) +
                                                    FANWEIGHT.Wt χ p (s - 1) ((FANCUTS.rhoV χ a) v) ≤
                                                  2 * Real.cos (Real.pi / (↑χ.order + 1)) *
                                                    FANWEIGHT.Wt χ p s ((FANCUTS.rhoV χ a) w))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`FANCONE.Ks`](VERIFY-DEFINITIONS-2.md#def-fancone-ks), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`FCJOINE.IsPrj`](VERIFY-DEFINITIONS-2.md#def-fcjoine-isprj), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCUTS.rhoV`](VERIFY-DEFINITIONS-2.md#def-fancuts-rhov), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`FANWEIGHT.Wt`](VERIFY-DEFINITIONS-2.md#def-fanweight-wt), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Lemma_4_7_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-4-7-b"></a>
**Lean theorem** `ClusterFan.Lemma_4_7_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_7_b : FANCONE.ENDS

def FANCONE.ENDS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              ∀ (s : ℤ) (x : ℤ × B),
                FANCONE.Xs χ ω a a' s x →
                  (x.1 = s → FANCONE.Lif χ a' x ∧ FANCONE.upV χ ω a' s (FANPLACE.dd χ x) = 0) ∧
                    (x.1 = s + ↑χ.order - 1 → FANCONE.dnV χ ω a s (FANPLACE.dd χ x) = 0)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANCONE.upV`](VERIFY-DEFINITIONS-2.md#def-fancone-upv), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCONE.dnV`](VERIFY-DEFINITIONS-2.md#def-fancone-dnv), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_4_7_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCONE.Xs χ ω a a' s x`.

The proof is in `Library/Steps/Fancone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-4-7-c"></a>
**Lean theorem** `ClusterFan.Lemma_4_7_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_7_c : FANCUTS.UNIT_FANCUTS

def FANCUTS.UNIT_FANCUTS : Prop :=
FANCUTS.RHO ∧ FANCUTS.OPS ∧ FANCUTS.XINV ∧ FANCUTS.SPAN
```

Definitions of the project: [`FANCUTS.RHO`](VERIFY-DEFINITIONS-2.md#def-fancuts-rho).

```text
'ClusterFan.Lemma_4_7_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fancuts.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-11"></a>
**Lean theorem** `ClusterFan.Lemma_11_11` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_11 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Lemma_11_11' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

- `ClusterFan.Printed_steps_of_Sections_4_and_5`: [statement](#thm-clusterfan-printed-steps-of-sections-4-and-5).

## Proposition 4.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-7). Status: formal proof.

Note: (1): Proposition_4_8_a, Proposition_4_8_b and Proposition_4_8_c and clause CUTW; (2): Time_bounds, all m >= 1; (3): clause CUTW, m >= 2; (1) and (3) for every m >= 1: clause (3) of Printed_steps_of_Sections_4_and_5.

<a id="thm-clusterfan-proposition-4-8-a"></a>
**Lean theorem** `ClusterFan.Proposition_4_8_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_8_a : FCJOINE.CUTOPS
```

This is the same proposition as in `ClusterFan.Lemma_4_7_a`: [statement](#thm-clusterfan-lemma-4-7-a).

```text
'ClusterFan.Proposition_4_8_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-4-8-b"></a>
**Lean theorem** `ClusterFan.Proposition_4_8_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_8_b : FANCONE.CONES

def FANCONE.CONES : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              ∀ (s : ℤ) (v : B →₀ ℝ),
                FANCONE.Ks χ ω a a' s v →
                  FANCONE.Ks χ ω a a' (s + 1) (FANCONE.upV χ ω a' s v) ∧
                    FANCONE.Ks χ ω a a' (s - 1) (FANCONE.dnV χ ω a s v)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCONE.upV`](VERIFY-DEFINITIONS-2.md#def-fancone-upv), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANCONE.Ks`](VERIFY-DEFINITIONS-2.md#def-fancone-ks), [`FANCONE.dnV`](VERIFY-DEFINITIONS-2.md#def-fancone-dnv), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

```text
'ClusterFan.Proposition_4_8_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCONE.Ks χ ω a a' s v`.

The proof is in `Library/Steps/Fancone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-4-8-c"></a>
**Lean theorem** `ClusterFan.Proposition_4_8_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_8_c : FANCUTS.UNIT_FANCUTS
```

This is the same proposition as in `ClusterFan.Lemma_4_7_c`: [statement](#thm-clusterfan-lemma-4-7-c).

```text
'ClusterFan.Proposition_4_8_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fancuts.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-11-12"></a>
**Lean theorem** `ClusterFan.Proposition_11_12` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_12 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Proposition_11_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-time-bounds"></a>
**Lean theorem** `ClusterFan.Time_bounds` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Time_bounds : FANTIMES.UNIT_TIMES

def FANTIMES.UNIT_TIMES : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        (∀ (C D : Set (ℤ × B)),
            (∀ y ∈ C, FANPLACE.Pl χ y) →
              (∀ y ∈ D, FANPLACE.Pl χ y) →
                ∀ (s : ℤ) (x : ℤ × B),
                  FANPLACE.Pl χ x →
                    s ≤ x.1 →
                      x.1 ≤ s + ↑χ.order - 1 →
                        (s < x.1 →
                            ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                              FANCONE.Can χ ω s (VIII11C.upm χ ω D s (FANPLACE.dd χ x)) Z e →
                                ∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ x.1) ∧
                          (x.1 < s + ↑χ.order - 1 →
                            ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                              FANCONE.Can χ ω s (VIII11C.dnm χ ω C s (FANPLACE.dd χ x)) Z e →
                                ∀ z ∈ Z, x.1 ≤ z.1 ∧ z.1 ≤ s + ↑χ.order - 2)) ∧
          (∀ (a a' : B → B →₀ ℝ),
              FANCHAR.Lists χ a →
                FANCHAR.Lists χ a' →
                  ∀ (s : ℤ) (x : ℤ × B),
                    FANCONE.Xs χ ω a a' s x →
                      (s < x.1 →
                          ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                            FANCONE.Can χ ω s (FANCONE.upV χ ω a' s (FANPLACE.dd χ x)) Z e →
                              ∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ x.1) ∧
                        (x.1 < s + ↑χ.order - 1 →
                          ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                            FANCONE.Can χ ω s (FANCONE.dnV χ ω a s (FANPLACE.dd χ x)) Z e →
                              ∀ z ∈ Z, x.1 ≤ z.1 ∧ z.1 ≤ s + ↑χ.order - 2)) ∧
            ∀ (st : B → B),
              (∀ (i : B),
                  ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                    -F16.simpleRoot (st i)) →
                ∀ (m : ℕ),
                  2 ≤ m →
                    ∀ (C D : Set (ℤ × B)),
                      VIII11C.MCl χ ω st m C →
                        VIII11C.MCl χ ω st m D →
                          (∀ a ∈ C,
                              ∀ b ∈ D,
                                ↑χ.order + 1 ≤ b.1 - a.1 →
                                  b.1 - a.1 ≤ VIII11C.per χ m - 1 →
                                    FANPLACE.ip M (FANPLACE.dd χ a) (FANPLACE.ll χ ω b) = 0) →
                            ∀ (s : ℤ) (x : ℤ × B),
                              VIII11C.Xm χ ω m C D s x →
                                (s < x.1 →
                                    ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                                      FANCONE.Can χ ω s (VIII11C.upm χ ω D s (FANPLACE.dd χ x)) Z e →
                                        ∀ z ∈ Z, VIII11C.Xm χ ω m C D (s + 1) z ∧ s + 1 ≤ z.1 ∧ z.1 ≤ x.1) ∧
                                  (x.1 < s + ↑χ.order - 1 →
                                    ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                                      FANCONE.Can χ ω s (VIII11C.dnm χ ω C s (FANPLACE.dd χ x)) Z e →
                                        ∀ z ∈ Z, VIII11C.Xm χ ω m C D (s - 1) z ∧ x.1 ≤ z.1 ∧ z.1 ≤ s + ↑χ.order - 2)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCONE.upV`](VERIFY-DEFINITIONS-2.md#def-fancone-upv), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII11C.Xm`](VERIFY-DEFINITIONS-3.md#def-viii11c-xm), [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`FANCONE.dnV`](VERIFY-DEFINITIONS-2.md#def-fancone-dnv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCONE.Can`](VERIFY-DEFINITIONS-2.md#def-fancone-can), [`VIII11C.upm`](VERIFY-DEFINITIONS-3.md#def-viii11c-upm), [`VIII11C.dnm`](VERIFY-DEFINITIONS-3.md#def-viii11c-dnm), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Time_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`.

The proof is in `Library/Steps/FanTimes.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

- `ClusterFan.Printed_steps_of_Sections_4_and_5`: [statement](#thm-clusterfan-printed-steps-of-sections-4-and-5).

## Lemma 4.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-8). Status: formal proof.

Note: m = 1: Lemma_4_9; m >= 2: clause CUTW of Cut_spaces_m; every m >= 1: clause (4) of Printed_steps_of_Sections_4_and_5.

<a id="thm-clusterfan-lemma-4-9"></a>
**Lean theorem** `ClusterFan.Lemma_4_9` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_9 : FANCUTS.SPAN

def FANCUTS.SPAN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              ∀ (G : Matrix B B ℝ),
                FANCHAR.IsWindow χ a a' G →
                  ∀ (s : ℤ),
                    Submodule.map (FANCUTS.rhoV χ a) (FANCHAR.cut χ a a' G s) =
                      Submodule.span ℝ (FANPLACE.dd χ '' {x : ℤ × B | FANCONE.Xs χ ω a a' s x})
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCUTS.rhoV`](VERIFY-DEFINITIONS-2.md#def-fancuts-rhov), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Lemma_4_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Fancuts.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-13"></a>
**Lean theorem** `ClusterFan.Lemma_11_13` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_13 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Lemma_11_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Cut_spaces_m`: [statement](#thm-clusterfan-cut-spaces-m).

- `ClusterFan.Printed_steps_of_Sections_4_and_5`: [statement](#thm-clusterfan-printed-steps-of-sections-4-and-5).

## Lemma 4.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-9). Status: formal proof.

<a id="thm-clusterfan-lemma-4-10"></a>
**Lean theorem** `ClusterFan.Lemma_4_10` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_4_10 : FANPERRON.UNIT_FANPERRON

def FANPERRON.UNIT_FANPERRON : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      ∃ (st : B → B),
        (∀ (i : B),
            ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
              -F16.simpleRoot (st i)) ∧
          (∀ (i : B), st (st i) = i) ∧
            (∃ (ρ : B → ℝ),
                (∀ (i : B), 0 < ρ i) ∧ (FANPERRON.Gam M).mulVec ρ = (2 * Real.cos (Real.pi / ↑χ.order)) • ρ) ∧
              ∀ (ρ : B → ℝ) (φ : ℝ),
                (∀ (i : B), 0 < ρ i) →
                  0 ≤ φ →
                    φ ≤ Real.pi →
                      (FANPERRON.Gam M).mulVec ρ = (2 * Real.cos φ) • ρ →
                        φ = Real.pi / ↑χ.order ∧ ∀ (i : B), ρ (st i) = ρ i
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_4_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanperron.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 4.10

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-10). Status: formal proof.

Note: Printed_Theorem_4_10 has the printed proof, for every m >= 1.

<a id="thm-clusterfan-theorem-4-15-a"></a>
**Lean theorem** `ClusterFan.Theorem_4_15_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_4_15_a : FCJOINE.CHAR
```

This is the same proposition as in `ClusterFan.Proposition_4_3_a`: [statement](#thm-clusterfan-proposition-4-3-a).

```text
'ClusterFan.Theorem_4_15_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-4-15-b"></a>
**Lean theorem** `ClusterFan.Theorem_4_15_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_4_15_b : FANCHAR.UNIT_FANCHAR
```

This is the same proposition as in `ClusterFan.Proposition_3_10`: [statement](#thm-clusterfan-proposition-3-10).

```text
'ClusterFan.Theorem_4_15_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanchar.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-4-15-c"></a>
**Lean theorem** `ClusterFan.Theorem_4_15_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_4_15_c : FANELEM.UNIT_FANELEM
```

This is the same proposition as in `ClusterFan.Proposition_4_3_c`: [statement](#thm-clusterfan-proposition-4-3-c).

```text
'ClusterFan.Theorem_4_15_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fanelem.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-printed-theorem-4-10"></a>
**Lean theorem** `ClusterFan.Printed_Theorem_4_10` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Printed_Theorem_4_10 : PRINTRAD.UNIT_PRINTRAD

def PRINTRAD.UNIT_PRINTRAD : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (st : B → B),
      (∀ (i : B),
          ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
            -F16.simpleRoot (st i)) →
        ∀ (m : ℕ),
          1 ≤ m →
            ∀ (C D : Set (ℤ × B)),
              VIII11M.IsCl χ st m C →
                VIII11M.IsCl χ st m D →
                  m = 1 ∨ VIII11M.Ml1 χ m C D →
                    ∀ (G : ℤ × B → ℤ × B → ℝ),
                      VIII11M.IsG χ m C D G →
                        (∃ (U : Module.End ℝ (VIII11M.CutQ χ st m C D G)), VIII11M.IsUpp χ st m C D G U) ∧
                          (∃ (D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)), VIII11M.IsDnn χ st m C D G D') ∧
                            ∀ (U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)),
                              VIII11M.IsUpp χ st m C D G U →
                                VIII11M.IsDnn χ st m C D G D' →
                                  ∀ (z : ℂ),
                                    Module.End.HasEigenvalue (LinearMap.baseChange ℂ (U + D')) z →
                                      ‖z‖ ≤ 2 * Real.cos (Real.pi / (↑χ.order + 1))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`VIII11M.Ml1`](VERIFY-DEFINITIONS-3.md#def-viii11m-ml1), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.IsUpp`](VERIFY-DEFINITIONS-3.md#def-viii11m-isupp), [`VIII11M.IsDnn`](VERIFY-DEFINITIONS-3.md#def-viii11m-isdnn).

```text
'ClusterFan.Printed_Theorem_4_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintRad.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 4.11 (sign law with a phase)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-11). Status: formal proof.

Note: m = 1 and the two sharp cases: Theorem_4_17; m >= 2: Phase_law_m; every m >= 1 and the two sharp cases, with the printed proof: Printed_Theorem_4_11_and_Theorem_A.

<a id="thm-clusterfan-theorem-4-17"></a>
**Lean theorem** `ClusterFan.Theorem_4_17` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_4_17 : PHASELAW.UNIT_PHASELAW

def PHASELAW.UNIT_PHASELAW : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              ∀ (G : Matrix B B ℝ),
                FANCHAR.IsWindow χ a a' G →
                  ∀ (x φ : ℝ),
                    0 < x →
                      0 < x + φ →
                        (↑χ.order + 1) * x + φ < Real.pi →
                          (PHASELAW.phM χ a a' G x φ).det ≠ 0 ∧
                            SignType.sign (PHASELAW.phM χ a a' G x φ).det = SignType.sign G.det) ∧
        ((∀ (k : ℝ), ∃ (μ : ℝ), PHASELAW.IsMu χ.order k μ) ∧
            (∀ (k μ : ℝ), PHASELAW.IsMu χ.order k μ → 2 * Real.cos (Real.pi / ↑χ.order) < μ) ∧
              ∀ (q μ : ℝ), 0 < q → PHASELAW.IsMu χ.order (-q) μ → μ < q + 1 / q) ∧
          (∀ (a a' : B → B →₀ ℝ),
              FANCHAR.Lists χ a →
                FANCHAR.Lists χ a' →
                  ∀ (G : Matrix B B ℝ),
                    FANCHAR.IsWindow χ a a' G →
                      ∀ (m : ℤ → ℝ),
                        (∀ (s : ℤ), m (s + (↑χ.order + 2)) = m s) →
                          (∀ (k μ : ℝ),
                              0 ≤ k →
                                PHASELAW.IsMu χ.order k μ →
                                  (∀ (s : ℤ), μ < m s) →
                                    (PHASELAW.kcM χ a a' G k m).det ≠ 0 ∧
                                      SignType.sign (PHASELAW.kcM χ a a' G k m).det = SignType.sign G.det) ∧
                            (∀ (q μ : ℝ),
                                0 < q →
                                  PHASELAW.IsMu χ.order (-q) μ →
                                    (∀ (s : ℤ), μ < m s ∧ m s < 2 * (1 + q ^ 2) / q - μ) →
                                      (PHASELAW.kcM χ a a' G (-q) m).det ≠ 0 ∧
                                        SignType.sign (PHASELAW.kcM χ a a' G (-q) m).det = SignType.sign G.det) ∧
                              ∀ (q : ℝ),
                                0 < q →
                                  (∀ (s : ℤ), q + 1 / q ≤ m s) →
                                    (PHASELAW.kcM χ a a' G (-q) m).det ≠ 0 ∧
                                      SignType.sign (PHASELAW.kcM χ a a' G (-q) m).det = SignType.sign G.det) ∧
            (∀ (a a' : B → B →₀ ℝ),
                FANCHAR.Lists χ a →
                  FANCHAR.Lists χ a' →
                    ∀ (G : Matrix B B ℝ),
                      FANCHAR.IsWindow χ a a' G →
                        ∀ (k μ N : ℝ),
                          PHASELAW.IsMu χ.order k μ →
                            μ < N →
                              (PHASELAW.kcM χ a a' G k fun (x : ℤ) ↦ N).det ≠ 0 ∧
                                SignType.sign (PHASELAW.kcM χ a a' G k fun (x : ℤ) ↦ N).det = SignType.sign G.det) ∧
              (∃ (a : B → B →₀ ℝ) (G : Matrix B B ℝ),
                  FANCHAR.Lists χ a ∧
                    FANCHAR.IsWindow χ a a G ∧
                      (∀ (x φ : ℝ), PHASELAW.phM χ a a G x φ = Real.sin (x + φ) • 1) ∧
                        ∀ (x φ : ℝ), x + φ = 0 → (PHASELAW.phM χ a a G x φ).det = 0) ∧
                ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
                  FANCHAR.Lists χ a ∧
                    FANCHAR.Lists χ a' ∧
                      FANCHAR.IsWindow χ a a' G ∧
                        (∀ (x φ : ℝ), PHASELAW.phM χ a a' G x φ = -Real.sin ((↑χ.order + 1) * x + φ) • 1) ∧
                          (∀ (x φ : ℝ), (↑χ.order + 1) * x + φ = Real.pi → (PHASELAW.phM χ a a' G x φ).det = 0) ∧
                            ∀ (k μ : ℝ), PHASELAW.IsMu χ.order k μ → (PHASELAW.kcM χ a a' G k fun (x : ℤ) ↦ μ).det = 0
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`PHASELAW.kcM`](VERIFY-DEFINITIONS-3.md#def-phaselaw-kcm), [`PHASELAW.IsMu`](VERIFY-DEFINITIONS-3.md#def-phaselaw-ismu), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`PHASELAW.phM`](VERIFY-DEFINITIONS-3.md#def-phaselaw-phm), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_4_17' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Phaselaw.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-phase-law-m"></a>
**Lean theorem** `ClusterFan.Phase_law_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Phase_law_m : FANPHASE.UNIT_PHASEM

def FANPHASE.UNIT_PHASEM : Prop :=
∀ {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ∀ (C D : Set (ℤ × B)),
              VIII11M.IsCl χ st m C →
                VIII11M.IsCl χ st m D →
                  VIII11M.Ml1 χ m C D →
                    ∀ (G : ℤ × B → ℤ × B → ℝ),
                      VIII11M.IsG χ m C D G →
                        ∀ (x z : B → ℤ × B),
                          VIII11M.Enu χ st m C x →
                            VIII11M.Enu χ st m D z →
                              ∀ (θ τ : ℝ),
                                0 < θ →
                                  0 < θ + τ →
                                    (↑χ.order + 1) * θ + τ < Real.pi →
                                      (Matrix.of fun (i j : B) ↦
                                              Real.sin (θ * ↑(VIII11M.Eab χ st m (x i) (z j)) + τ) *
                                                VIII11M.Gm χ st m G x z i j).det ≠
                                          0 ∧
                                        SignType.sign
                                            (Matrix.of fun (i j : B) ↦
                                                Real.sin (θ * ↑(VIII11M.Eab χ st m (x i) (z j)) + τ) *
                                                  VIII11M.Gm χ st m G x z i j).det =
                                          SignType.sign (VIII11M.Gm χ st m G x z).det
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Ml1`](VERIFY-DEFINITIONS-3.md#def-viii11m-ml1), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Phase_law_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `VIII11M.IsCl χ st m C`, `VIII11M.IsCl χ st m D`, `VIII11M.Ml1 χ m C D`, `VIII11M.IsG χ m C D G`, `VIII11M.Enu χ st m C x`, `VIII11M.Enu χ st m D z`, `0 < θ`, `0 < θ + τ`, `(↑χ.order + 1) * θ + τ < Real.pi`.

The proof is in `Library/Steps/FanPhaseB.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-11-16"></a>
**Lean theorem** `ClusterFan.Theorem_11_16` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_16 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Theorem_11_16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-printed-theorem-4-11-and-theorem-a"></a>
**Lean theorem** `ClusterFan.Printed_Theorem_4_11_and_Theorem_A` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Printed_Theorem_4_11_and_Theorem_A : PRINTPHASE.UNIT_PRINTPHASE

def PRINTPHASE.UNIT_PRINTPHASE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (m : ℕ),
          1 ≤ m →
            ∀ (st : B → B),
              (∀ (i : B),
                  ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                    -F16.simpleRoot (st i)) →
                ∀ (C D : Set (ℤ × B)),
                  VIII11M.IsCl χ st m C →
                    VIII11M.IsCl χ st m D →
                      VIII11M.Ml1 χ m C D →
                        ∀ (G : ℤ × B → ℤ × B → ℝ),
                          VIII11M.IsG χ m C D G →
                            ∀ (x z : B → ℤ × B),
                              VIII11M.Enu χ st m C x →
                                VIII11M.Enu χ st m D z →
                                  ∀ (θ τ : ℝ),
                                    0 < θ →
                                      0 < θ + τ →
                                        (↑χ.order + 1) * θ + τ < Real.pi →
                                          (VIII11M.Gm χ st m G x z).det ≠ 0 ∧
                                            (Matrix.of fun (i j : B) =>
                                                    Real.sin (θ * ↑(VIII11M.Eab χ st m (x i) (z j)) + τ) *
                                                      VIII11M.Gm χ st m G x z i j).det ≠
                                                0 ∧
                                              SignType.sign
                                                  (Matrix.of fun (i j : B) =>
                                                      Real.sin (θ * ↑(VIII11M.Eab χ st m (x i) (z j)) + τ) *
                                                        VIII11M.Gm χ st m G x z i j).det =
                                                SignType.sign (VIII11M.Gm χ st m G x z).det) ∧
        (∀ (a a' : B → B →₀ ℝ),
            FANCHAR.Lists χ a →
              FANCHAR.Lists χ a' →
                (∃! G : Matrix B B ℝ, FANCHAR.IsWindow χ a a' G) ∧
                  ∀ (G : Matrix B B ℝ),
                    FANCHAR.IsWindow χ a a' G →
                      G.det ≠ 0 ∧
                        ∀ (θ τ : ℝ),
                          0 < θ →
                            0 < θ + τ →
                              (↑χ.order + 1) * θ + τ < Real.pi →
                                (PHASELAW.phM χ a a' G θ τ).det ≠ 0 ∧
                                  SignType.sign (PHASELAW.phM χ a a' G θ τ).det = SignType.sign G.det) ∧
          (∃ (a : B → B →₀ ℝ) (G : Matrix B B ℝ),
              FANCHAR.Lists χ a ∧
                FANCHAR.IsWindow χ a a G ∧
                  (∀ (θ τ : ℝ), PHASELAW.phM χ a a G θ τ = Real.sin (θ + τ) • 1) ∧
                    ∀ (θ τ : ℝ), θ + τ = 0 → (PHASELAW.phM χ a a G θ τ).det = 0) ∧
            (∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
                FANCHAR.Lists χ a ∧
                  FANCHAR.Lists χ a' ∧
                    FANCHAR.IsWindow χ a a' G ∧
                      (∀ (θ τ : ℝ), PHASELAW.phM χ a a' G θ τ = -Real.sin ((↑χ.order + 1) * θ + τ) • 1) ∧
                        ∀ (θ τ : ℝ), (↑χ.order + 1) * θ + τ = Real.pi → (PHASELAW.phM χ a a' G θ τ).det = 0) ∧
              (∀ (a a' : B → B →₀ ℝ),
                  FANCHAR.Lists χ a →
                    FANCHAR.Lists χ a' →
                      ∀ (G : Matrix B B ℝ),
                        FANCHAR.IsWindow χ a a' G →
                          G.det ≠ 0 ∧
                            ∀ (θ : ℝ),
                              0 < θ →
                                θ < Real.pi / (↑χ.order + 1) →
                                  (Matrix.of fun (i j : B) => Real.sin (θ * ↑(FANCHAR.Eab χ a a' i j)) * G i j).det ≠
                                      0 ∧
                                    SignType.sign
                                        (Matrix.of fun (i j : B) =>
                                            Real.sin (θ * ↑(FANCHAR.Eab χ a a' i j)) * G i j).det =
                                      SignType.sign G.det) ∧
                ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
                  FANCHAR.Lists χ a ∧
                    FANCHAR.Lists χ a' ∧
                      FANCHAR.IsWindow χ a a' G ∧
                        (Matrix.of fun (i j : B) =>
                              Real.sin (Real.pi / (↑χ.order + 1) * ↑(FANCHAR.Eab χ a a' i j)) * G i j).det =
                          0
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`VIII11M.Ml1`](VERIFY-DEFINITIONS-3.md#def-viii11m-ml1), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`PHASELAW.phM`](VERIFY-DEFINITIONS-3.md#def-phaselaw-phm), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

```text
'ClusterFan.Printed_Theorem_4_11_and_Theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintPhase.lean`, with a hand proof and a fidelity statement in the comments.

## Remark 4.12

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-12). Status: formal proof.

<a id="thm-clusterfan-remark-4-16-a"></a>
**Lean theorem** `ClusterFan.Remark_4_16_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_4_16_a : FCJOINE.KAPPA

def FCJOINE.KAPPA : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (a : B → B →₀ ℝ), FANCHAR.Lists χ a) ∧
        ∀ (a : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            ∃ (k : B → B →₀ ℝ),
              (∀ (k' : B → B →₀ ℝ), MOALLPAIRS.IsK χ a k' ↔ k' = k) ∧
                FANCHAR.Lists χ k ∧
                  (∃ (G : Matrix B B ℝ) (T : Module.End ℝ (FANELEM.CutSum χ a k G)) (X :
                      Module.End ℝ (FANELEM.Quo χ a k G T)),
                      FANCHAR.IsWindow χ a k G ∧
                        FANELEM.IsShift χ a k G T ∧
                          FCJOINE.IsMo χ a k G T X ∧ X.HasEigenvalue (2 * Real.cos (Real.pi / (↑χ.order + 1)))) ∧
                    ∀ (G : Matrix B B ℝ),
                      FANCHAR.IsWindow χ a k G →
                        ∀ (T : Module.End ℝ (FANELEM.CutSum χ a k G)),
                          FANELEM.IsShift χ a k G T →
                            ∃ (x : Module.Finite ℝ (FANELEM.Quo χ a k G T)),
                              ∀ (X : Module.End ℝ (FANELEM.Quo χ a k G T)),
                                FCJOINE.IsMo χ a k G T X →
                                  LinearMap.charpoly X =
                                      Polynomial.Chebyshev.S ℝ (↑χ.order + 1 - 1) ^ Fintype.card B ∧
                                    (LinearMap.charpoly X).IsRoot (2 * Real.cos (Real.pi / (↑χ.order + 1))) ∧
                                      (∀ (r : ℝ),
                                          (LinearMap.charpoly X).IsRoot r →
                                            r ≤ 2 * Real.cos (Real.pi / (↑χ.order + 1))) ∧
                                        X.HasEigenvalue (2 * Real.cos (Real.pi / (↑χ.order + 1)))
```

Definitions of the project: [`FCJOINE.IsMo`](VERIFY-DEFINITIONS-2.md#def-fcjoine-ismo), [`FANELEM.Quo`](VERIFY-DEFINITIONS-2.md#def-fanelem-quo), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANELEM.IsShift`](VERIFY-DEFINITIONS-2.md#def-fanelem-isshift), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`FANELEM.CutSum`](VERIFY-DEFINITIONS-2.md#def-fanelem-cutsum), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`MOALLPAIRS.IsK`](VERIFY-DEFINITIONS-3.md#def-moallpairs-isk), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Remark_4_16_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-4-16-b"></a>
**Lean theorem** `ClusterFan.Remark_4_16_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_4_16_b : FANREST.RADIUS

def FANREST.RADIUS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (Polynomial.eval (2 * Real.cos (Real.pi / (↑χ.order + 1))) (Polynomial.Chebyshev.S ℝ ↑χ.order) = 0 ∧
          ∀ (m : ℝ),
            Polynomial.eval m (Polynomial.Chebyshev.S ℝ ↑χ.order) = 0 → m ≤ 2 * Real.cos (Real.pi / (↑χ.order + 1))) ∧
        ∀ (b : B → B →₀ ℝ),
          FANCHAR.Lists χ b →
            (FANCHAR.Lists χ fun (j : B) ↦ F16.Rphi χ (b j)) ∧
              FANCHAR.IsWindow χ (fun (j : B) ↦ F16.Rphi χ (b j)) b (-1) ∧
                ∀ (U D : Module.End ℝ ↥(FANCHAR.cutSeq χ (fun (j : B) ↦ F16.Rphi χ (b j)) b (-1))),
                  FANCHAR.IsUp χ (fun (j : B) ↦ F16.Rphi χ (b j)) b (-1) U →
                    FANCHAR.IsDn χ (fun (j : B) ↦ F16.Rphi χ (b j)) b (-1) D →
                      ∀ (m : ℝ),
                        LinearMap.det (m • 1 - (U + D)) =
                          Polynomial.eval m (Polynomial.Chebyshev.S ℝ ↑χ.order) ^ Fintype.card B
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Remark_4_16_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanrest.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-4-16-c"></a>
**Lean theorem** `ClusterFan.Remark_4_16_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_4_16_c : FANCHAR.UNIT_FANCHAR
```

This is the same proposition as in `ClusterFan.Proposition_3_10`: [statement](#thm-clusterfan-proposition-3-10).

```text
'ClusterFan.Remark_4_16_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanchar.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-4-16-d"></a>
**Lean theorem** `ClusterFan.Remark_4_16_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_4_16_d : FANELEM.UNIT_FANELEM
```

This is the same proposition as in `ClusterFan.Proposition_4_3_c`: [statement](#thm-clusterfan-proposition-4-3-c).

```text
'ClusterFan.Remark_4_16_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fanelem.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 4.13

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-13). Status: formal proof.

<a id="thm-clusterfan-proposition-4-18"></a>
**Lean theorem** `ClusterFan.Proposition_4_18` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_4_18 : FTCUT.UNIT_FTCUT

def FTCUT.UNIT_FTCUT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          ∀ (G : Matrix B B ℝ),
            FANCHAR.IsWindow χ a a' G →
              (∀ (s : ℤ),
                  (∃! r : W, FTCUT.IsTrans χ a a' s r) ∧
                    ∀ (r : W),
                      FTCUT.IsTrans χ a a' s r →
                        Module.Finite ℝ ↥(FANCHAR.cut χ a a' G s) ∧
                          Set.InjOn ⇑(FTCUT.rootMap χ a) ↑(FANCHAR.cut χ a a' G s) ∧
                            Submodule.map (FTCUT.rootMap χ a) (FANCHAR.cut χ a a' G s) =
                                ((F16.CoxeterSystem.geometricRepresentation cs) r - LinearMap.id).range ∧
                              Module.finrank ℝ ↥(FANCHAR.cut χ a a' G s) = PRINTBR.reflLen cs r ∧
                                LinearMap.det ((F16.CoxeterSystem.geometricRepresentation cs) r) =
                                  (-1) ^ Module.finrank ℝ ↥(FANCHAR.cut χ a a' G s)) ∧
                (∀ (s : ℤ),
                    Module.finrank ℝ ↥(FANCHAR.cut χ a a' G (s + 1)) +
                        {j : B | ∃ (m : ℤ), FANCHAR.time χ (a' j) m = s}.ncard =
                      Module.finrank ℝ ↥(FANCHAR.cut χ a a' G s) +
                        {i : B | ∃ (m : ℤ), FANCHAR.time χ (a i) m = s}.ncard) ∧
                  (∀ (s : ℤ) (m m' : B → ℤ),
                      (∀ (i : B), s ≤ FANCHAR.time χ (a i) (m i) ∧ FANCHAR.time χ (a i) (m i) ≤ s + ↑χ.order + 1) →
                        (∀ (j : B),
                            s ≤ FANCHAR.time χ (a' j) (m' j) ∧ FANCHAR.time χ (a' j) (m' j) ≤ s + ↑χ.order + 1) →
                          ↑(Module.finrank ℝ ↥(FANCHAR.cutSeq χ a a' G)) =
                            ∑ j : B, FANCHAR.time χ (a' j) (m' j) - ∑ i : B, FANCHAR.time χ (a i) (m i) +
                              (↑χ.order + 2) * ↑(Module.finrank ℝ ↥(FANCHAR.cut χ a a' G s))) ∧
                    ∀ (r : ℤ → W),
                      (∀ (s : ℤ), FTCUT.IsTrans χ a a' s (r s)) →
                        Module.finrank ℝ ↥(FANCHAR.cutSeq χ a a' G) =
                            ∑ s ∈ Finset.range (χ.order + 2), PRINTBR.reflLen cs (r ↑s) ∧
                          (FTCUT.brP χ a a' G).det.natDegree =
                            ∑ s ∈ Finset.range (χ.order + 2), PRINTBR.reflLen cs (r ↑s)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FTCUT.rootMap`](VERIFY-DEFINITIONS-2.md#def-ftcut-rootmap), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FTCUT.IsTrans`](VERIFY-DEFINITIONS-2.md#def-ftcut-istrans), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.cut`](VERIFY-DEFINITIONS-2.md#def-fanchar-cut), [`PRINTBR.reflLen`](VERIFY-DEFINITIONS-3.md#def-printbr-refllen), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FTCUT.brP`](VERIFY-DEFINITIONS-2.md#def-ftcut-brp), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Proposition_4_18' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Ftcut.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 4.14

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-4-14). Status: formal proof.

<a id="thm-clusterfan-corollary-4-19"></a>
**Lean theorem** `ClusterFan.Corollary_4_19` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_4_19 : CLOCKCOEF.UNIT_CLOCKCOEF

def CLOCKCOEF.UNIT_CLOCKCOEF : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          ∀ (G : Matrix B B ℝ),
            FANCHAR.IsWindow χ a a' G →
              G.det ≠ 0 ∧
                (∀ (m : ℝ), Polynomial.eval m (CLOCKCOEF.clockPol χ a a' G) = (FANCHAR.brM χ a a' G m).det / G.det) ∧
                  (CLOCKCOEF.clockPol χ a a' G).Monic ∧
                    (CLOCKCOEF.clockPol χ a a' G).natDegree = Module.finrank ℝ ↥(FANCHAR.cutSeq χ a a' G) ∧
                      ∀ (m₀ : ℝ),
                        2 * Real.cos (Real.pi / (↑χ.order + 1)) ≤ m₀ →
                          (∀ (k : ℕ), 0 ≤ ((Polynomial.taylor m₀) (CLOCKCOEF.clockPol χ a a' G)).coeff k) ∧
                            (2 * Real.cos (Real.pi / (↑χ.order + 1)) < m₀ →
                              ∀ k ≤ (CLOCKCOEF.clockPol χ a a' G).natDegree,
                                0 < ((Polynomial.taylor m₀) (CLOCKCOEF.clockPol χ a a' G)).coeff k)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`CLOCKCOEF.clockPol`](VERIFY-DEFINITIONS-2.md#def-clockcoef-clockpol), [`FANCHAR.brM`](VERIFY-DEFINITIONS-2.md#def-fanchar-brm), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Corollary_4_19' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Clockcoef.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 5.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-1). Status: formal proof.

Note: m = 1: Lemma_5_1_a and Lemma_5_1_b; m >= 2: Lemma_11_4.

<a id="thm-clusterfan-lemma-5-1-a"></a>
**Lean theorem** `ClusterFan.Lemma_5_1_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_1_a : FANPAIRS.CLASSES
```

This is the same proposition as in `ClusterFan.Theorem_B_b`: [entry 1.8](VERIFY.md#entry-1-8).

```text
'ClusterFan.Lemma_5_1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanpairs.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-5-1-b"></a>
**Lean theorem** `ClusterFan.Lemma_5_1_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_1_b : FANJOIN.NOTATION

def FANJOIN.NOTATION : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          FANJOIN.IsStar cs st →
            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
              F74.IsDecoration cs χ k →
                (∀ (x : ℤ × B),
                    FANPLACE.Pl χ x →
                      ∀ (y : B →₀ ℝ),
                        (0 ≤ x.1 → x.1 ≤ ↑χ.order + 1 → FANJOIN.cl χ st x y = { root := FANJOIN.bt χ x, pt := y }) ∧
                          FANJOIN.cl χ st (x.1 + ↑χ.order + 2, st x.2) (-y) = FANJOIN.cl χ st x y) ∧
                  ((∀ (v : F16.CPFVtx B),
                        v ∈ F16.verts (F16.cpf cs χ) ↔
                          v.root ∈ F16.aPos cs ∧
                            ∃ (g : W),
                              v.pt = ((F16.CoxeterSystem.geometricRepresentation cs) g) ((FANJOIN.lamb χ ω) v.root)) ∧
                      (∀ (s : Finset (F16.CPFVtx B)),
                          s ∈ F16.cpf cs χ ↔
                            ∃ f ∈ F16.gammaC χ,
                              ∃ (g : W),
                                ↑s =
                                  (fun (b : B →₀ ℝ) ↦
                                      { root := b,
                                        pt :=
                                          ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                            ((FANJOIN.lamb χ ω) b) }) ''
                                    ↑f) ∧
                        ∀ (v : F16.CPFVtx B),
                          v ∈ F16.verts (F16.cpf cs χ) ↔
                            ∃ (x : ℤ × B),
                              FANPLACE.Pl χ x ∧
                                ∃ (g : W),
                                  v =
                                    FANJOIN.cl χ st x
                                      (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x))) ∧
                    ((∀ (p : (B →₀ ℝ) → ℤ),
                          FANJOIN.IsPosition χ p →
                            ∀ v ∈ F16.verts (F16.cpf cs χ),
                              F74.xiRay χ k { half := false, vtx := v } = FANJOIN.zy χ (p v.root) v.pt ∧
                                F74.xiRay χ k { half := true, vtx := v } = FANJOIN.zy χ (p v.root + 1) v.pt) ∧
                        ∀ (x : ℤ × B),
                          FANPLACE.Pl χ x →
                            ∀ (y : B →₀ ℝ),
                              F74.xiRay χ k { half := false, vtx := FANJOIN.cl χ st x y } = FANJOIN.zy χ x.1 y ∧
                                F74.xiRay χ k { half := true, vtx := FANJOIN.cl χ st x y } =
                                  FANJOIN.zy χ (x.1 + 1) y) ∧
                      (∀ (x : ℤ × B),
                          FANPLACE.Pl χ x →
                            ∀ (g : W) (y : B →₀ ℝ),
                              y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x) →
                                F16.Rx χ (FANJOIN.cl χ st x y) = FANJOIN.cl χ st (x.1 + 2, x.2) y ∧
                                  F16.Sx χ (FANJOIN.cl χ st x y) = FANJOIN.cl χ st (-x.1, x.2) y ∧
                                    F16.SRx χ (FANJOIN.cl χ st x y) = FANJOIN.cl χ st (-x.1 - 2, x.2) y) ∧
                        ∀ v ∈ F16.verts (F16.cpf cs χ),
                          F16.Rx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                            F16.Sx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                              F16.SRx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                                (∀ (b : Bool),
                                    F74.xiRay χ k { half := b, vtx := F16.Rx χ v } =
                                      FANREAL.zpw χ 2 (F74.xiRay χ k { half := b, vtx := v })) ∧
                                  F74.xiRay χ k { half := false, vtx := F16.Sx χ v } =
                                      FANZETA.conj (F74.xiRay χ k { half := false, vtx := v }) ∧
                                    F74.xiRay χ k { half := true, vtx := F16.SRx χ v } =
                                        FANZETA.conj (F74.xiRay χ k { half := true, vtx := v }) ∧
                                      F16.Rx χ (F16.SRx χ v) = F16.Sx χ v ∧
                                        ∀ (w : W) (b : Bool),
                                          F74.xiRay χ k
                                              { half := b,
                                                vtx :=
                                                  F16.Tmap χ (if b = true then F16.Refl.SR else F16.Refl.S) w v } =
                                            (F74.sigmaW cs w) (F74.xiRay χ k { half := b, vtx := v })
```

Definitions of the project: [`F74.sigmaW`](VERIFY-DEFINITIONS-2.md#def-f74-sigmaw), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`FANJOIN.bt`](VERIFY-DEFINITIONS-2.md#def-fanjoin-bt), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANJOIN.lamb`](VERIFY-DEFINITIONS-2.md#def-fanjoin-lamb), [`FANJOIN.IsPosition`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isposition), [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`FANJOIN.zy`](VERIFY-DEFINITIONS-2.md#def-fanjoin-zy), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_5_1_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANJOIN.IsStar cs st`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-4"></a>
**Lean theorem** `ClusterFan.Lemma_11_4` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_4 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Lemma_11_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 5.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-2). Status: formal proof.

Note: the Lean statement compares the condition without places with the condition with places.

<a id="thm-clusterfan-lemma-5-2"></a>
**Lean theorem** `ClusterFan.Lemma_5_2` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_2 : FANLINK.UNIT_FANLINK
```

This is the same proposition as in `ClusterFan.Theorem_B_c`: [entry 1.9](VERIFY.md#entry-1-9).

```text
'ClusterFan.Lemma_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `a ∈ F16.aPos cs`, `b ∈ F16.aPos cs`.

The proof is in `Library/Steps/Fanlink.lean`, with a hand proof and a fidelity statement in the comments.

## Remark 5.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-3). Status: formal proof.

Note: the condition without places: Lemma_5_2.

- `ClusterFan.Lemma_5_2`: [statement](#thm-clusterfan-lemma-5-2).

## Definition 5.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-4). Status: definition, nothing to prove.

<a id="thm-clusterfan-definition-11-5-a"></a>
**Lean theorem** `ClusterFan.Definition_11_5_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Definition_11_5_a : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Definition_11_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-definition-11-5-b"></a>
**Lean theorem** `ClusterFan.Definition_11_5_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Definition_11_5_b : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Definition_11_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-definition-11-5-c"></a>
**Lean theorem** `ClusterFan.Definition_11_5_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Definition_11_5_c : VIII11J.UNIT_VIII11J

def VIII11J.UNIT_VIII11J : Prop :=
∀ {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [inst_3 : Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃! st : B → B,
            ∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) ∧
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              VIII11J.MATCH cs χ st m ∧
                VIII11J.T111 cs χ st m ∧ VIII11J.C112 cs χ st m ∧ VIII11J.S4M cs χ st m ∧ VIII11J.REM1 χ st
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII11J.T111`](VERIFY-DEFINITIONS-3.md#def-viii11j-t111), [`VIII11J.S4M`](VERIFY-DEFINITIONS-3.md#def-viii11j-s4m), [`VIII11J.C112`](VERIFY-DEFINITIONS-3.md#def-viii11j-c112), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`VIII11J.REM1`](VERIFY-DEFINITIONS-3.md#def-viii11j-rem1), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11J.MATCH`](VERIFY-DEFINITIONS-3.md#def-viii11j-match), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Definition_11_5_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11j.lean`, with a hand proof and a fidelity statement in the comments.

## Definition 5.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-5). Status: definition, nothing to prove.

Note: a definition. Definition_11_18 has the fan of the linked pairs for m >= 2. For m = 1 the cones of the linked pairs of facets are in Linked_pairs, and Theorem_B_c compares the linked pairs with the relation that the Lean fan uses.

<a id="thm-clusterfan-definition-11-18"></a>
**Lean theorem** `ClusterFan.Definition_11_18` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Definition_11_18 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Definition_11_18' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 5.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-6). Status: formal proof.

Note: Lemma_11_6 is for m >= 2; every m >= 1: clause (5) of Printed_steps_of_Sections_4_and_5.

<a id="thm-clusterfan-lemma-11-6"></a>
**Lean theorem** `ClusterFan.Lemma_11_6` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_6 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Lemma_11_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Printed_steps_of_Sections_4_and_5`: [statement](#thm-clusterfan-printed-steps-of-sections-4-and-5).

## Proposition 5.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-7). Status: formal proof.

Note: Printed_Proposition_5_7 has the printed proof, for every s; Printed_Propositions_5_7_to_5_10 has the case s = 0.

<a id="thm-clusterfan-proposition-5-3"></a>
**Lean theorem** `ClusterFan.Proposition_5_3` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_5_3 : FANPAIRS.PAIRS

def FANPAIRS.PAIRS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
              FANCHAR.Lists χ a →
                FANCHAR.Lists χ a' →
                  FANCHAR.IsWindow χ a a' G →
                    ∀ (s : ℤ) (r : W),
                      FANTWO.IsTrans χ a a' G s r →
                        ∀ (g g' : W),
                          (∀ v ∈ FANPAIRS.vset χ a g s, ∀ v' ∈ FANPAIRS.vset χ a' g' s, F74.mixedAdj cs χ ω k v v') ↔
                            g' = g * r
```

Definitions of the project: [`FANPAIRS.vset`](VERIFY-DEFINITIONS.md#def-fanpairs-vset), [`FANTWO.IsTrans`](VERIFY-DEFINITIONS-2.md#def-fantwo-istrans), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.mixedAdj`](VERIFY-DEFINITIONS.md#def-f74-mixedadj), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`, `FANTWO.IsTrans χ a a' G s r`.

The proof is in `Library/Steps/Fanpairs.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-printed-proposition-5-7"></a>
**Lean theorem** `ClusterFan.Printed_Proposition_5_7` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Printed_Proposition_5_7 : PRINTTRN.UNIT_PRINTTRN

def PRINTTRN.UNIT_PRINTTRN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (st : B → B),
      (∀ (i : B),
          ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
            -F16.simpleRoot (st i)) →
        ∀ (C D : Set (ℤ × B)),
          VIII11M.IsCl χ st 1 C →
            VIII11M.IsCl χ st 1 D →
              (∃ (G : ℤ × B → ℤ × B → ℝ), VIII11M.IsG χ 1 C D G) ∧
                ∀ (G : ℤ × B → ℤ × B → ℝ),
                  VIII11M.IsG χ 1 C D G →
                    ∀ (s : ℤ),
                      ∃ (r : W),
                        (∀ b ∈ VIII11M.Wn χ 1 D s,
                            ((F16.CoxeterSystem.geometricRepresentation cs) r) (FUSSPL.lv χ b) =
                              PRINTTRN.yC χ C G s b) ∧
                          (∀ (r' : W),
                              (∀ b ∈ VIII11M.Wn χ 1 D s,
                                  ((F16.CoxeterSystem.geometricRepresentation cs) r') (FUSSPL.lv χ b) =
                                    PRINTTRN.yC χ C G s b) →
                                r' = r) ∧
                            ∀ (g g' : W),
                              VIII11M.Linked χ st 1 (VIII11M.fac χ st 1 C g s) (VIII11M.fac χ st 1 D g' s) ↔ g' = g * r
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`PRINTTRN.yC`](VERIFY-DEFINITIONS-7.md#def-printtrn-yc), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.fac`](VERIFY-DEFINITIONS.md#def-viii11m-fac).

```text
'ClusterFan.Printed_Proposition_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintTrn.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-printed-propositions-5-7-to-5-10"></a>
**Lean theorem** `ClusterFan.Printed_Propositions_5_7_to_5_10` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Printed_Propositions_5_7_to_5_10 : PRINTFIVE.UNIT_PRINTFIVE

def PRINTFIVE.UNIT_PRINTFIVE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (x y : B → ℤ × (B →₀ ℝ)),
      FUSSP1.Lst cs χ 1 x →
        FUSSP1.Lst cs χ 1 y →
          ((∃! G : Matrix B B ℝ, FANCHAR.IsWindow χ (fun (i : B) => (x i).2) (fun (j : B) => (y j).2) G) ∧
              ∃ (r : W),
                ∀ (u : W),
                  (∀ (i j : B),
                      FUSSP1.Lkd cs χ 1 (x i, FUSSP1.lw χ (x i))
                        (y j, ((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (y j)))) ↔
                    u = r) ∧
            ∀ (u : W),
              (∀ (i j : B),
                  FUSSP1.Lkd cs χ 1 (x i, FUSSP1.lw χ (x i))
                    (y j, ((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (y j)))) →
                (∀ (P : Matrix B B ℝ),
                    (∀ (j : B),
                        ((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (y j)) =
                          ∑ i : B, P i j • FUSSP1.lw χ (x i)) →
                      (Matrix.of fun (i j : B) =>
                              P i j * Real.sin (Real.pi * (↑(y j).1 + 1 - ↑(x i).1) / (↑χ.order + 2))).det ≠
                          0 ∧
                        SignType.sign
                            (Matrix.of fun (i j : B) =>
                                P i j * Real.sin (Real.pi * (↑(y j).1 + 1 - ↑(x i).1) / (↑χ.order + 2))).det =
                          SignType.sign (Finsupp.basisSingleOne.det fun (i : B) => (x i).2) *
                            SignType.sign (Finsupp.basisSingleOne.det fun (j : B) => (y j).2)) ∧
                  (∀ (b₀ : B),
                      (∃ (y' : B → ℤ × (B →₀ ℝ)) (u' : W),
                          FUSSP1.Lst cs χ 1 y' ∧
                            (∀ (i : B), i ≠ b₀ → y' i = y i) ∧
                              y' b₀ ≠ y b₀ ∧
                                (∀ (i : B),
                                    i ≠ b₀ →
                                      ((F16.CoxeterSystem.geometricRepresentation cs) u') (FUSSP1.lw χ (y' i)) =
                                        ((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (y i))) ∧
                                  (∀ (i j : B),
                                      FUSSP1.Lkd cs χ 1 (x i, FUSSP1.lw χ (x i))
                                        (y' j,
                                          ((F16.CoxeterSystem.geometricRepresentation cs) u') (FUSSP1.lw χ (y' j)))) ∧
                                    SignType.sign (Finsupp.basisSingleOne.det fun (j : B) => (y' j).2) =
                                      -SignType.sign (Finsupp.basisSingleOne.det fun (j : B) => (y j).2)) ∧
                        ∀ (y₁ y₂ : B → ℤ × (B →₀ ℝ)) (u₁ u₂ : W),
                          FUSSP1.Lst cs χ 1 y₁ →
                            FUSSP1.Lst cs χ 1 y₂ →
                              (∀ (i : B), i ≠ b₀ → y₁ i = y i) →
                                (∀ (i : B), i ≠ b₀ → y₂ i = y i) →
                                  y₁ b₀ ≠ y b₀ →
                                    y₂ b₀ ≠ y b₀ →
                                      (∀ (i j : B),
                                          FUSSP1.Lkd cs χ 1 (x i, FUSSP1.lw χ (x i))
                                            (y₁ j,
                                              ((F16.CoxeterSystem.geometricRepresentation cs) u₁)
                                                (FUSSP1.lw χ (y₁ j)))) →
                                        (∀ (i j : B),
                                            FUSSP1.Lkd cs χ 1 (x i, FUSSP1.lw χ (x i))
                                              (y₂ j,
                                                ((F16.CoxeterSystem.geometricRepresentation cs) u₂)
                                                  (FUSSP1.lw χ (y₂ j)))) →
                                          y₁ = y₂ ∧ u₁ = u₂) ∧
                    ∀ (p q : B → ℝ),
                      (∀ (i : B), 0 ≤ p i) →
                        (∀ (j : B), 0 ≤ q j) →
                          ∑ i : B, (p i * Real.sin (↑(x i).1 * Real.pi / (↑χ.order + 2))) • FUSSP1.lw χ (x i) +
                                ∑ j : B,
                                  (q j * Real.sin ((↑(y j).1 + 1) * Real.pi / (↑χ.order + 2))) •
                                    ((F16.CoxeterSystem.geometricRepresentation cs) u) (FUSSP1.lw χ (y j)) =
                              0 →
                            (∀ (i : B), p i * Real.sin (↑(x i).1 * Real.pi / (↑χ.order + 2)) = 0) ∧
                              ∀ (j : B), q j * Real.sin ((↑(y j).1 + 1) * Real.pi / (↑χ.order + 2)) = 0
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSP1.Lst`](VERIFY-DEFINITIONS.md#def-fussp1-lst), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSP1.lw`](VERIFY-DEFINITIONS.md#def-fussp1-lw), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FUSSP1.Lkd`](VERIFY-DEFINITIONS-7.md#def-fussp1-lkd).

```text
'ClusterFan.Printed_Propositions_5_7_to_5_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintFive.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 5.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-8). Status: formal proof.

Note: Printed_Propositions_5_7_to_5_10 has a form of this proposition, with the steps of the printed proof; its comment names the differences.

<a id="thm-clusterfan-proposition-5-4"></a>
**Lean theorem** `ClusterFan.Proposition_5_4` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_5_4 : FANPAIRS.DET

def FANPAIRS.DET : Prop :=
∀ (B : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (β : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ))),
  ∃ (ε : SignType),
    ε ≠ 0 ∧
      ∀ (W : Type) (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W] (cs : CoxeterSystem M W),
        F16.IsIrreducible M →
          ∀ (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsDecoration cs χ k →
              ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
                FANCHAR.Lists χ a →
                  FANCHAR.Lists χ a' →
                    FANCHAR.IsWindow χ a a' G →
                      ∀ (r : W),
                        FANTWO.IsTrans χ a a' G 0 r →
                          ∀ (g : W),
                            β.det
                                  (Sum.elim
                                    (fun (i : B) ↦
                                      F74.xiRay χ k
                                        { half := false,
                                          vtx :=
                                            { root := a i,
                                              pt :=
                                                ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                                  (F16.xv χ (a i)) } })
                                    fun (j : B) ↦
                                    F74.xiRay χ k
                                      { half := true,
                                        vtx :=
                                          { root := a' j,
                                            pt :=
                                              ((F16.CoxeterSystem.geometricRepresentation cs) (g * r))
                                                (F16.xv χ (a' j)) } }) ≠
                                0 ∧
                              SignType.sign
                                  (β.det
                                    (Sum.elim
                                      (fun (i : B) ↦
                                        F74.xiRay χ k
                                          { half := false,
                                            vtx :=
                                              { root := a i,
                                                pt :=
                                                  ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                                    (F16.xv χ (a i)) } })
                                      fun (j : B) ↦
                                      F74.xiRay χ k
                                        { half := true,
                                          vtx :=
                                            { root := a' j,
                                              pt :=
                                                ((F16.CoxeterSystem.geometricRepresentation cs) (g * r))
                                                  (F16.xv χ (a' j)) } })) =
                                ε * FANDET.ori a * FANDET.ori a'
```

Definitions of the project: [`FANTWO.IsTrans`](VERIFY-DEFINITIONS-2.md#def-fantwo-istrans), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANDET.ori`](VERIFY-DEFINITIONS.md#def-fandet-ori), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_5_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fanpairs.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Printed_Propositions_5_7_to_5_10`: [statement](#thm-clusterfan-printed-propositions-5-7-to-5-10).

## Proposition 5.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-9). Status: formal proof.

Note: Printed_Propositions_5_7_to_5_10 has a form of this proposition, with the steps of the printed proof; its comment names the differences.

<a id="thm-clusterfan-proposition-5-5"></a>
**Lean theorem** `ClusterFan.Proposition_5_5` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_5_5 : FANPAIRS.WALLS

def FANPAIRS.WALLS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ c ∈ F1.facets (F74.Xi cs χ ω k),
              ∀ v ∈ c,
                ∃ c' ∈ F1.facets (F74.Xi cs χ ω k),
                  c' ≠ c ∧
                    (∀ d ∈ F1.facets (F74.Xi cs χ ω k), c.erase v ⊆ d ↔ d = c ∨ d = c') ∧
                      ∃ (l : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                        (∀ u ∈ c.erase v, l (F74.xiRay χ k u) = 0) ∧
                          0 < l (F74.xiRay χ k v) ∧ (∃ u ∈ c', u ∉ c) ∧ ∀ u ∈ c', u ∉ c → l (F74.xiRay χ k u) < 0
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_5_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `c ∈ F1.facets (F74.Xi cs χ ω k)`, `v ∈ c`.

The proof is in `Library/Steps/Fanpairs.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Printed_Propositions_5_7_to_5_10`: [statement](#thm-clusterfan-printed-propositions-5-7-to-5-10).

## Proposition 5.10

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-10). Status: formal proof.

Note: m >= 2: Proposition_11_23; m = 1: Real_points_one; m = 1 with the printed proof: Printed_Propositions_5_7_to_5_10.

<a id="thm-clusterfan-proposition-11-23"></a>
**Lean theorem** `ClusterFan.Proposition_11_23` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_23 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Proposition_11_23' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-real-points-one"></a>
**Lean theorem** `ClusterFan.Real_points_one` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Real_points_one : FANCOMP.REALPTS

def FANCOMP.REALPTS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ f ∈ F74.Xi cs χ ω k,
              ∀ (c : F74.XiVtx B → ℝ),
                (∀ v ∈ f, 0 ≤ c v) →
                  (∑ v ∈ f, c v • F74.xiRay χ k v).2 = 0 → ∀ v ∈ f, 0 < c v → (F74.xiRay χ k v).2 = 0
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Real_points_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`, `f ∈ F74.Xi cs χ ω k`, `∀ v ∈ f, 0 ≤ c v`, `(∑ v ∈ f, c v • F74.xiRay χ k v).2 = 0`, `v ∈ f`, `0 < c v`.

The proof is in `Library/Steps/Fancomp.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Printed_Propositions_5_7_to_5_10`: [statement](#thm-clusterfan-printed-propositions-5-7-to-5-10).

## Lemma 5.11

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-11). Status: formal proof.

<a id="thm-clusterfan-lemma-11-24"></a>
**Lean theorem** `ClusterFan.Lemma_11_24` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_24 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Lemma_11_24' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 5.12

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-12). Status: formal proof.

Note: m >= 2: Lemma_11_25; m = 1: Star_one.

<a id="thm-clusterfan-lemma-11-25"></a>
**Lean theorem** `ClusterFan.Lemma_11_25` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_25 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Lemma_11_25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-star-one"></a>
**Lean theorem** `ClusterFan.Star_one` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Star_one : FANCOMP.STAR1

def FANCOMP.STAR1 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∀ (c : B → ℝ),
                (∀ (i : B), 0 < c i) →
                  ∀ f ∈ F1.facets (F74.Xi cs χ ω k),
                    (∑ i : B, c i • (1 / 2) • ω i, 0) ∈ F74.coneOf (F74.xiRay χ k) f →
                      ∃ (e : B → Bool), FANCOMP.Sg χ ω k f e) ∧
              (∀ f ∈ F1.facets (F74.Xi cs χ ω k),
                  ∀ f' ∈ F1.facets (F74.Xi cs χ ω k),
                    ∀ (e : B → Bool), FANCOMP.Sg χ ω k f e → FANCOMP.Sg χ ω k f' e → f = f') ∧
                ∀ (e : B → Bool),
                  ∃ f ∈ F1.facets (F74.Xi cs χ ω k),
                    FANCOMP.Sg χ ω k f e ∧
                      ∀ (c : B → ℝ),
                        (∀ (i : B), 0 < c i) → (∑ i : B, c i • (1 / 2) • ω i, 0) ∈ F74.coneOf (F74.xiRay χ k) f
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANCOMP.Sg`](VERIFY-DEFINITIONS-2.md#def-fancomp-sg), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Star_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fancomp.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-5-6"></a>
**Lean theorem** `ClusterFan.Lemma_5_6` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_6 : FANPAIRS.POINTED

def FANPAIRS.POINTED : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          FANCHAR.IsWindow χ a a' G →
            ∀ (r : W),
              FANTWO.IsTrans χ a a' G 0 r →
                ∀ (c c' : B → ℝ),
                  (∀ (i : B), 0 ≤ c i) →
                    (∀ (j : B), 0 ≤ c' j) →
                      (∀ (i : B), HXT41.levIdx χ (a i) = 0 → c i = 0) →
                        (∀ (j : B), HXT41.levIdx χ (a' j) = χ.order + 1 → c' j = 0) →
                          ∑ i : B, c i • F16.xv χ (a i) +
                                ((F16.CoxeterSystem.geometricRepresentation cs) r) (∑ j : B, c' j • F16.xv χ (a' j)) =
                              0 →
                            (∀ (i : B), c i = 0) ∧ ∀ (j : B), c' j = 0
```

Definitions of the project: [`FANTWO.IsTrans`](VERIFY-DEFINITIONS-2.md#def-fantwo-istrans), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_5_6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`, `FANTWO.IsTrans χ a a' G 0 r`, `∀ (i : B), 0 ≤ c i`, `∀ (j : B), 0 ≤ c' j`, `∀ (i : B), HXT41.levIdx χ (a i) = 0 → c i = 0`, `∀ (j : B), HXT41.levIdx χ (a' j) = χ.order + 1 → c' j = 0`, `∑ i : B, c i • F16.xv χ (a i) + ((F16.CoxeterSystem.geometricRepresentation cs) r) (∑ j : B, c' j • F16.xv χ (a' j)) = 0`.

The proof is in `Library/Steps/Fanpairs.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 5.13

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-13). Status: formal proof.

<a id="thm-clusterfan-lemma-5-7"></a>
**Lean theorem** `ClusterFan.Lemma_5_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_7 : FANREAL.UNIT_FANREAL

def FANREAL.UNIT_FANREAL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∀ (c : B → ℝ),
                (∀ (i : B), 0 < c i) →
                  {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                        (∃ f ∈ F1.facets (F74.Xi cs χ ω k), K = F74.coneOf (F74.xiRay χ k) f) ∧
                          (∑ i : B, c i • ω i, 0) ∈ K} =
                      {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ (e : B → Bool), K = FANREAL.sectorCone χ ω e} ∧
                    {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                          (∃ f ∈ F1.facets (F74.Xi cs χ ω k), K = F74.coneOf (F74.xiRay χ k) f) ∧
                            (∑ i : B, c i • ω i, 0) ∈ K}.ncard =
                      2 ^ Fintype.card B) ∧
              (∀ (m : ℤ),
                  {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                      K ∈ FANZETA.cones cs χ ω k ∧ K ⊆ FANREAL.zpw χ m '' FANREAL.realPart B} =
                    {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                      ∃ (w : W) (J : Finset B), K = FANREAL.zpw χ m '' FANREAL.chamberFace cs ω w J}) ∧
                (∀ (v : F74.XiVtx B),
                    {v} ∈ F74.Xi cs χ ω k →
                      ∃ (m : ℤ),
                        0 ≤ m ∧
                          m ≤ ↑χ.order + 1 ∧ F74.coneOf (F74.xiRay χ k) {v} ⊆ FANREAL.zpw χ m '' FANREAL.realPart B) ∧
                  ∀ (m m' : ℤ),
                    0 ≤ m →
                      m < m' →
                        m' ≤ ↑χ.order + 1 →
                          FANREAL.zpw χ m '' FANREAL.realPart B ∩ FANREAL.zpw χ m' '' FANREAL.realPart B = {0}
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANREAL.realPart`](VERIFY-DEFINITIONS-2.md#def-fanreal-realpart), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANREAL.chamberFace`](VERIFY-DEFINITIONS-2.md#def-fanreal-chamberface), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FANREAL.sectorCone`](VERIFY-DEFINITIONS-2.md#def-fanreal-sectorcone), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_5_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanreal.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Star_one`: [statement](#thm-clusterfan-star-one).

## Lemma 5.14

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-14). Status: formal proof.

Note: m = 1: part (1) is Lemma_5_8_a, Lemma_5_8_b and Lemma_5_8_c; part (2) is in Theorem_B_d; parts (3) and (4) are Linked_pairs. m >= 2: all four parts are Lemma_11_19.

- `ClusterFan.Theorem_B_d`: [entry 1.10](VERIFY.md#entry-1-10).

<a id="thm-clusterfan-linked-pairs"></a>
**Lean theorem** `ClusterFan.Linked_pairs` (import `ClusterFan.Statements`). New in `cluster-fan-v1.2`.

Clause 1: the names in Lean are the printed `R`, `S₁`, `S₂`, `w`, `ρ₁` and `ρ₂`. Clause 2: "linked" (Definition 1.1 of the fan paper) does not depend on the choice of the places. Clause 3 is part (3). Clauses 4 to 7 are part (4), with the image of each cone.

```lean
theorem ClusterFan.Linked_pairs : LINKONE.UNIT_LINKONE

def LINKONE.UNIT_LINKONE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          FANJOIN.IsStar cs st →
            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
              F74.IsDecoration cs χ k →
                (∀ (x : ℤ × B),
                    FANPLACE.Pl χ x →
                      ∀ (g : W) (y : B →₀ ℝ),
                        y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x) →
                          F16.Rx χ (FANJOIN.cl χ st x y) = FANJOIN.cl χ st (x.1 + 2, x.2) y ∧
                            F16.Sx χ (FANJOIN.cl χ st x y) = FANJOIN.cl χ st (-x.1, x.2) y ∧
                              F16.SRx χ (FANJOIN.cl χ st x y) = FANJOIN.cl χ st (-x.1 - 2, x.2) y ∧
                                (∀ (w : W),
                                    F16.act cs w (FANJOIN.cl χ st x y) =
                                      FANJOIN.cl χ st x (((F16.CoxeterSystem.geometricRepresentation cs) w) y)) ∧
                                  F74.xiRay χ k { half := false, vtx := FANJOIN.cl χ st x y } = FANJOIN.zy χ x.1 y ∧
                                    F74.xiRay χ k { half := true, vtx := FANJOIN.cl χ st x y } =
                                      FANJOIN.zy χ (x.1 + 1) y) ∧
                  (∀ (x x' : ℤ × B),
                      FANPLACE.Pl χ x →
                        FANPLACE.Pl χ x' →
                          -1 ≤ x'.1 - x.1 →
                            x'.1 - x.1 ≤ ↑χ.order + 1 →
                              ∀ (y y' : B →₀ ℝ),
                                (∃ (g : W),
                                    y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x)) →
                                  (∃ (g : W),
                                      y' = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x')) →
                                    (LINKONE.Linked χ ω st (FANJOIN.cl χ st x y) (FANJOIN.cl χ st x' y') ↔
                                      ∃ (g : W),
                                        y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x) ∧
                                          y' =
                                            ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                              (FANPLACE.ll χ ω x'))) ∧
                    (∀ (v v' : F16.CPFVtx B),
                        LINKONE.Linked χ ω st v v' →
                          (∀ (w : W), LINKONE.Linked χ ω st (F16.act cs w v) (F16.act cs w v')) ∧
                            LINKONE.Linked χ ω st (F16.Rx χ v') v ∧
                              LINKONE.Linked χ ω st (F16.Sx χ v) (F16.SRx χ v')) ∧
                      (∀ (A A' : Finset (F16.CPFVtx B)),
                          LINKONE.LinkedF cs χ ω st A A' →
                            (∀ (w : W),
                                LINKONE.LinkedF cs χ ω st (Finset.image (F16.act cs w) A)
                                    (Finset.image (F16.act cs w) A') ∧
                                  FANZETA.wmul cs w '' LINKONE.tau χ k A A' =
                                    LINKONE.tau χ k (Finset.image (F16.act cs w) A)
                                      (Finset.image (F16.act cs w) A')) ∧
                              (LINKONE.LinkedF cs χ ω st (Finset.image (F16.Rx χ) A') A ∧
                                  FANZETA.zmul χ '' LINKONE.tau χ k A A' =
                                    LINKONE.tau χ k (Finset.image (F16.Rx χ) A') A) ∧
                                LINKONE.LinkedF cs χ ω st (Finset.image (F16.Sx χ) A) (Finset.image (F16.SRx χ) A') ∧
                                  FANZETA.conj '' LINKONE.tau χ k A A' =
                                    LINKONE.tau χ k (Finset.image (F16.Sx χ) A) (Finset.image (F16.SRx χ) A')) ∧
                        (∀ (w : W),
                            Set.BijOn (fun (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ FANZETA.wmul cs w '' K)
                              (LINKONE.Taus cs χ ω st k) (LINKONE.Taus cs χ ω st k)) ∧
                          Set.BijOn (fun (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ FANZETA.zmul χ '' K)
                              (LINKONE.Taus cs χ ω st k) (LINKONE.Taus cs χ ω st k) ∧
                            Set.BijOn (fun (K : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ FANZETA.conj '' K)
                              (LINKONE.Taus cs χ ω st k) (LINKONE.Taus cs χ ω st k)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANZETA.wmul`](VERIFY-DEFINITIONS.md#def-fanzeta-wmul), [`LINKONE.LinkedF`](VERIFY-DEFINITIONS-5.md#def-linkone-linkedf), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LINKONE.Taus`](VERIFY-DEFINITIONS-5.md#def-linkone-taus), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`LINKONE.Linked`](VERIFY-DEFINITIONS-5.md#def-linkone-linked), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`FANZETA.zmul`](VERIFY-DEFINITIONS.md#def-fanzeta-zmul), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`LINKONE.tau`](VERIFY-DEFINITIONS-5.md#def-linkone-tau), [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`FANJOIN.zy`](VERIFY-DEFINITIONS-2.md#def-fanjoin-zy), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Linked_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANJOIN.IsStar cs st`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Linkone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-5-8-a"></a>
**Lean theorem** `ClusterFan.Lemma_5_8_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_8_a : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Lemma_5_8_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-5-8-b"></a>
**Lean theorem** `ClusterFan.Lemma_5_8_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_8_b : FANRS.UNIT_FANRS

def FANRS.UNIT_FANRS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ b ∈ F16.aPos cs,
          ∀ (m : ℤ) (g : W) (y : B →₀ ℝ),
            y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANCHAR.lft χ m (F16.xv χ b)) →
              (∃ b' ∈ F16.aPos cs,
                  ∃ (m' : ℤ),
                    FANCHAR.time χ b' m' = FANCHAR.time χ b m + 2 ∧
                      (∃ (g' : W),
                          y = ((F16.CoxeterSystem.geometricRepresentation cs) g') (FANCHAR.lft χ m' (F16.xv χ b'))) ∧
                        F16.Rx χ (FANPAIRS.cls b m y) = FANPAIRS.cls b' m' y) ∧
                (∃ b' ∈ F16.aPos cs,
                    ∃ (m' : ℤ),
                      FANCHAR.time χ b' m' = -FANCHAR.time χ b m ∧
                        (∃ (g' : W),
                            y =
                              ((F16.CoxeterSystem.geometricRepresentation cs) g') (FANCHAR.lft χ m' (F16.xv χ b'))) ∧
                          F16.Sx χ (FANPAIRS.cls b m y) = FANPAIRS.cls b' m' y) ∧
                  ∃ b' ∈ F16.aPos cs,
                    ∃ (m' : ℤ),
                      FANCHAR.time χ b' m' = -FANCHAR.time χ b m - 2 ∧
                        (∃ (g' : W),
                            y =
                              ((F16.CoxeterSystem.geometricRepresentation cs) g') (FANCHAR.lft χ m' (F16.xv χ b'))) ∧
                          F16.SRx χ (FANPAIRS.cls b m y) = FANPAIRS.cls b' m' y) ∧
        (FANRS.IsAut (F16.cpf cs χ) (F16.Rx χ) ∧
            FANRS.IsAut (F16.cpf cs χ) (F16.Sx χ) ∧ FANRS.IsAut (F16.cpf cs χ) (F16.SRx χ)) ∧
          (∀ (w : W),
              ∀ v ∈ F16.verts (F16.cpf cs χ),
                F16.Rx χ (F16.act cs w v) = F16.act cs w (F16.Rx χ v) ∧
                  F16.Sx χ (F16.act cs w v) = F16.act cs w (F16.Sx χ v) ∧
                    F16.SRx χ (F16.act cs w v) = F16.act cs w (F16.SRx χ v)) ∧
            ∀ v ∈ F16.verts (F16.cpf cs χ),
              F16.Sx χ (F16.Sx χ v) = v ∧
                F16.SRx χ (F16.SRx χ v) = v ∧
                  F16.Rx χ (F16.SRx χ v) = F16.Sx χ v ∧
                    F16.Rx χ (F16.Sx χ (F16.Rx χ (F16.Sx χ v))) = v ∧ (F16.Rx χ)^[χ.order + 2] v = v
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANRS.IsAut`](VERIFY-DEFINITIONS-2.md#def-fanrs-isaut), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`FANPAIRS.cls`](VERIFY-DEFINITIONS.md#def-fanpairs-cls), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_5_8_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanrs.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-5-8-c"></a>
**Lean theorem** `ClusterFan.Lemma_5_8_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_5_8_c : REM8.DIH1

def REM8.DIH1 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      ∃ (R : Equiv.Perm ↥(F16.verts (F16.cpf cs χ))) (S₁ : Equiv.Perm ↥(F16.verts (F16.cpf cs χ))) (S₂ :
        Equiv.Perm ↥(F16.verts (F16.cpf cs χ))),
        (∀ (v : ↥(F16.verts (F16.cpf cs χ))), ↑(R v) = F16.Rx χ ↑v) ∧
          (∀ (v : ↥(F16.verts (F16.cpf cs χ))), ↑(S₁ v) = F16.Sx χ ↑v) ∧
            (∀ (v : ↥(F16.verts (F16.cpf cs χ))), ↑(S₂ v) = F16.SRx χ ↑v) ∧
              REM8.IsDih (χ.order + 2) R S₁ S₂ ∧
                ∀ (w : W),
                  ∃ (hw : ∀ v ∈ F16.verts (F16.cpf cs χ), F16.act cs w v ∈ F16.verts (F16.cpf cs χ)),
                    (∀ F ∈ Subgroup.closure {R, S₁},
                        ∀ (v : ↥(F16.verts (F16.cpf cs χ))), ↑(F ⟨F16.act cs w ↑v, ⋯⟩) = F16.act cs w ↑(F v)) ∧
                      ∀ (k : ℤ) (T : F16.CPFVtx B → F16.CPFVtx B),
                        (∀ (v : F16.CPFVtx B) (hv : v ∈ F16.verts (F16.cpf cs χ)),
                            T v = ↑((R ^ k * S₁) ⟨F16.act cs w v, ⋯⟩)) →
                          F16.SimpIso (F16.orbitC (F16.cpf cs χ) T)
                              (F16.orbitC (F16.cpf cs χ) (F16.Tmap χ F16.Refl.S w)) ∨
                            F16.SimpIso (F16.orbitC (F16.cpf cs χ) T)
                              (F16.orbitC (F16.cpf cs χ) (F16.Tmap χ F16.Refl.SR w))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`REM8.IsDih`](VERIFY-DEFINITIONS-3.md#def-rem8-isdih), [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_5_8_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-19"></a>
**Lean theorem** `ClusterFan.Lemma_11_19` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_19 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Lemma_11_19' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

## Remark 5.15

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-15). Status: formal proof.

Note: the sentence that quotes the definitions and the result of Josuat-Verges is compared with that paper, not proved.

<a id="thm-clusterfan-remark-5-9-a"></a>
**Lean theorem** `ClusterFan.Remark_5_9_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_a : P7REFL.UNIT_P7REFL

def P7REFL.UNIT_P7REFL : Prop :=
∀ (Q : F18.CoxFactor),
  ((∀ (a b : Q.B →₀ ℝ) (r : ℝ), P7REFL.lamv Q (r • a + b) = r • P7REFL.lamv Q a + P7REFL.lamv Q b) ∧
      ∀ (ω : Q.B → Q.B →₀ ℝ),
        (∀ (i j : Q.B),
            ((F16.CoxeterMatrix.geometricForm Q.M) (F16.simpleRoot j)) (ω i) = if j = i then 1 / 2 else 0) →
          ∀ (i : Q.B), P7REFL.lamv Q (F16.simpleRoot i) = if Q.chi.colour i = true then ω i else -ω i) ∧
    (∀ (F : F16.Refl),
        ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
          F16.Fx Q.chi F v =
            if ∃ (i : Q.B), Q.chi.colour i = P7REFL.fixCls F ∧ v.root = -F16.simpleRoot i then v
            else
              { root := ((F16.CoxeterSystem.geometricRepresentation Q.cs) (Q.chi.prod !P7REFL.fixCls F)) v.root,
                pt := -v.pt }) ∧
      (∀ (F : F16.Refl),
          F18.IsSimpAut (F16.cpf Q.cs Q.chi) (F16.Fx Q.chi F) ∧
            (∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi), F16.Fx Q.chi F (F16.Fx Q.chi F v) = v) ∧
              ∀ (w : Q.G),
                ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
                  F16.Fx Q.chi F (F16.act Q.cs w v) = F16.act Q.cs w (F16.Fx Q.chi F v)) ∧
        ∀ T ∈ F16.gammaC Q.chi,
          ∀ (g : Q.G),
            P7REFL.lamFace Q T g ∈ F16.cpf Q.cs Q.chi ∧
              Finset.image (P7REFL.labJ Q) T ∈ F16.gammaC Q.chi ∧
                Finset.image (F16.Fx Q.chi F16.Refl.SR) (P7REFL.lamFace Q T g) =
                  P7REFL.lamFace Q (Finset.image (P7REFL.labJ Q) T) (g * P7REFL.uJ Q T)
```

Definitions of the project: [`F18.IsSimpAut`](VERIFY-DEFINITIONS-2.md#def-f18-issimpaut), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P7REFL.lamFace`](VERIFY-DEFINITIONS-3.md#def-p7refl-lamface), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`P7REFL.lamv`](VERIFY-DEFINITIONS-3.md#def-p7refl-lamv), [`P7REFL.labJ`](VERIFY-DEFINITIONS-3.md#def-p7refl-labj), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`P7REFL.uJ`](VERIFY-DEFINITIONS-3.md#def-p7refl-uj), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`P7REFL.fixCls`](VERIFY-DEFINITIONS-3.md#def-p7refl-fixcls), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

```text
'ClusterFan.Remark_5_9_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/P7refl.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-b"></a>
**Lean theorem** `ClusterFan.Remark_5_9_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_b : FANJOIN.NOTATION
```

This is the same proposition as in `ClusterFan.Lemma_5_1_b`: [statement](#thm-clusterfan-lemma-5-1-b).

```text
'ClusterFan.Remark_5_9_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANJOIN.IsStar cs st`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-c"></a>
**Lean theorem** `ClusterFan.Remark_5_9_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_c : FLJOINW.JVREM

def FLJOINW.JVREM : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (Φ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)),
          FLJOINW.IsIdent χ Φ ∧
            FLJOINW.IsIso χ (P1C.swapC χ) (FLJOINW.negF Φ) ∧
              ∃ (S : Equiv.Perm (FLJOINW.Pairs χ)) (SR : Equiv.Perm (FLJOINW.Pairs χ)),
                FLJOINW.IsSrc χ S SR ∧
                  (∃ (R : Equiv.Perm (FLJOINW.Vtx χ)) (S₁ : Equiv.Perm (FLJOINW.Vtx χ)) (S₂ :
                      Equiv.Perm (FLJOINW.Vtx χ)),
                      FLJOINW.IsPrt χ R S₁ S₂ ∧
                        REM8.IsDih (χ.order + 2) R S₁ S₂ ∧
                          FLJOINW.Carries Φ S S₁ ∧
                            FLJOINW.Carries Φ SR S₂ ∧
                              ∃ (e : ↥(Subgroup.closure {S, SR}) ≃* ↥(Subgroup.closure {R, S₁})),
                                ∀ (g : ↥(Subgroup.closure {S, SR})), FLJOINW.Carries Φ ↑g ↑(e g)) ∧
                    ∃ (R : Equiv.Perm (FLJOINW.Vtx (P1C.swapC χ))) (S₁ : Equiv.Perm (FLJOINW.Vtx (P1C.swapC χ))) (S₂ :
                      Equiv.Perm (FLJOINW.Vtx (P1C.swapC χ))),
                      FLJOINW.IsPrt (P1C.swapC χ) R S₁ S₂ ∧
                        REM8.IsDih (χ.order + 2) R S₁ S₂ ∧
                          FLJOINW.Carries (FLJOINW.negF Φ) S S₂ ∧
                            FLJOINW.Carries (FLJOINW.negF Φ) SR S₁ ∧
                              ∃ (e : ↥(Subgroup.closure {S, SR}) ≃* ↥(Subgroup.closure {R, S₁})),
                                ∀ (g : ↥(Subgroup.closure {S, SR})), FLJOINW.Carries (FLJOINW.negF Φ) ↑g ↑(e g)) ∧
        (Fintype.card B = 1 →
          ∀ (S SR : F16.CPFVtx B → F16.CPFVtx B),
            (∀ (v : F16.CPFVtx B), SR v = P1C.Fpt χ v) →
              (∀ (v : F16.CPFVtx B), S v = P1C.negV (P1C.Fpt (P1C.swapC χ) (P1C.negV v))) →
                (∀ v ∈ F16.verts (F16.cpf cs χ), S v = F16.Sx χ v ∧ SR v = F16.SRx χ v) ∧
                  ∀ v ∈ F16.verts (F16.cpf cs (P1C.swapC χ)),
                    P1C.negV (S (P1C.negV v)) = F16.SRx (P1C.swapC χ) v ∧
                      P1C.negV (SR (P1C.negV v)) = F16.Sx (P1C.swapC χ) v)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FLJOINW.negF`](VERIFY-DEFINITIONS-2.md#def-fljoinw-negf), [`P1C.negV`](VERIFY-DEFINITIONS-3.md#def-p1c-negv), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FLJOINW.IsIso`](VERIFY-DEFINITIONS-2.md#def-fljoinw-isiso), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`REM8.IsDih`](VERIFY-DEFINITIONS-3.md#def-rem8-isdih), [`FLJOINW.IsSrc`](VERIFY-DEFINITIONS-2.md#def-fljoinw-issrc), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`P1C.Fpt`](VERIFY-DEFINITIONS-3.md#def-p1c-fpt), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`FLJOINW.IsPrt`](VERIFY-DEFINITIONS-2.md#def-fljoinw-isprt), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FLJOINW.Vtx`](VERIFY-DEFINITIONS-2.md#def-fljoinw-vtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FLJOINW.Pairs`](VERIFY-DEFINITIONS-2.md#def-fljoinw-pairs), [`P1C.swapC`](VERIFY-DEFINITIONS-3.md#def-p1c-swapc), [`FLJOINW.Carries`](VERIFY-DEFINITIONS-2.md#def-fljoinw-carries), [`FLJOINW.IsIdent`](VERIFY-DEFINITIONS-2.md#def-fljoinw-isident), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Remark_5_9_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fljoinw.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-d"></a>
**Lean theorem** `ClusterFan.Remark_5_9_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_d : P4R61.UNIT_P4R61

def P4R61.UNIT_P4R61 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (b : B →₀ ℝ) (i : B),
          2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (Printed.labelPoint χ b) =
            if χ.colour i = true then b i else -b i) ∧
        (∀ (v : F16.CPFVtx B),
            v ∈ F16.verts (F16.cpf cs χ) ↔
              v.root ∈ F16.aPos cs ∧
                ∃ (x : W), v.pt = ((F16.CoxeterSystem.geometricRepresentation cs) x) (Printed.labelPoint χ v.root)) ∧
          (∀ (s : Finset (F16.CPFVtx B)),
              s ∈ F16.cpf cs χ ↔ ∃ T ∈ F16.gammaC χ, ∃ (x : W), s = Printed.pointsFace χ T x) ∧
            (∀ x ∈ P1B.cpfJV cs χ, P1C.srJV χ x = P1C.sJV χ (P4R61.rJV χ x)) ∧
              (∃ (Φ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)),
                  (∀ f ∈ F48.gammaJV χ,
                      ∀ (x : W),
                        Φ (f, PRINTBR.coset x (P3P214N.Wbar cs χ f)) = Printed.pointsFace χ f (x * χ.prod false)) ∧
                    Set.BijOn Φ (P1B.cpfJV cs χ) ↑(F16.cpf cs χ) ∧
                      (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, Φ x ⊆ Φ y ↔ P1B.LeJV x y) ∧
                        (∀ (u : W),
                            ∀ x ∈ P1B.cpfJV cs χ, Φ (x.1, PRINTBR.coset u x.2) = Finset.image (F16.act cs u) (Φ x)) ∧
                          ∀ x ∈ P1B.cpfJV cs χ,
                            (P1C.sJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (P1C.sJV χ x) = Finset.image (P4R61.SV χ) (Φ x)) ∧
                              (P1C.srJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (P1C.srJV χ x) = Finset.image (P4R61.SRV χ) (Φ x)) ∧
                                P4R61.rJV χ x ∈ P1B.cpfJV cs χ ∧
                                  Φ (P4R61.rJV χ x) = Finset.image (P4R61.RV χ) (Φ x)) ∧
                (∀ v ∈ F16.verts (F16.cpf cs χ),
                    P4R61.SV χ v = F16.Sx χ v ∧ P4R61.SRV χ v = F16.SRx χ v ∧ P4R61.RV χ v = F16.Rx χ v) ∧
                  ∀ T ∈ F16.gammaC χ,
                    ∀ (x : W),
                      Finset.image (P4R61.SV χ) (Printed.pointsFace χ T x) =
                          Printed.pointsFace χ (Finset.image (F16.Sphi χ) T) (x * P4R61.cOff χ false T) ∧
                        Finset.image (P4R61.SRV χ) (Printed.pointsFace χ T x) =
                            Printed.pointsFace χ (Finset.image (fun (b : B →₀ ℝ) ↦ F16.Sphi χ (F16.Rphi χ b)) T)
                              (x * P4R61.cOff χ true T) ∧
                          Finset.image (P4R61.RV χ) (Printed.pointsFace χ T x) =
                            Printed.pointsFace χ (Finset.image (F16.Rphi χ) T)
                              (x * P4R61.cOff χ true T *
                                P4R61.cOff χ false (Finset.image (fun (b : B →₀ ℝ) ↦ F16.Sphi χ (F16.Rphi χ b)) T))
```

Definitions of the project: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C.sJV`](VERIFY-DEFINITIONS-3.md#def-p1c-sjv), [`P4R61.cOff`](VERIFY-DEFINITIONS-3.md#def-p4r61-coff), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F48.gammaJV`](VERIFY-DEFINITIONS-2.md#def-f48-gammajv), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`PRINTBR.coset`](VERIFY-DEFINITIONS-3.md#def-printbr-coset), [`P1B.LeJV`](VERIFY-DEFINITIONS-3.md#def-p1b-lejv), [`Printed.pointsFace`](VERIFY-DEFINITIONS-3.md#def-printed-pointsface), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`P4R61.SV`](VERIFY-DEFINITIONS-3.md#def-p4r61-sv), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`Printed.labelPoint`](VERIFY-DEFINITIONS-3.md#def-printed-labelpoint), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Sphi`](VERIFY-DEFINITIONS.md#def-f16-sphi), [`Printed.Vector`](VERIFY-DEFINITIONS-3.md#def-printed-vector), [`P3P214N.Wbar`](VERIFY-DEFINITIONS-3.md#def-p3p214n-wbar), [`P4R61.SRV`](VERIFY-DEFINITIONS-3.md#def-p4r61-srv), [`P4R61.rJV`](VERIFY-DEFINITIONS-3.md#def-p4r61-rjv), [`P1C.srJV`](VERIFY-DEFINITIONS-3.md#def-p1c-srjv), [`P4R61.RV`](VERIFY-DEFINITIONS-3.md#def-p4r61-rv), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

```text
'ClusterFan.Remark_5_9_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/P4r61.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-e"></a>
**Lean theorem** `ClusterFan.Remark_5_9_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_e : P1C.FLIB

def P1C.FLIB : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ v ∈ F16.verts (F16.cpf cs χ), P1C.Fpt χ v = F16.SRx χ v) ∧
        ∀ v ∈ F16.verts (F16.cpf cs χ), P1C.Fpt (P1C.swapC χ) (P1C.negV v) = P1C.negV (F16.Sx χ v)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C.negV`](VERIFY-DEFINITIONS-3.md#def-p1c-negv), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`P1C.Fpt`](VERIFY-DEFINITIONS-3.md#def-p1c-fpt), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`P1C.swapC`](VERIFY-DEFINITIONS-3.md#def-p1c-swapc).

```text
'ClusterFan.Remark_5_9_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/P1c.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-f"></a>
**Lean theorem** `ClusterFan.Remark_5_9_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_f : P3P214N.UNIT_P3P214N

def P3P214N.UNIT_P3P214N : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (b : B →₀ ℝ) (i : B),
          2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (Printed.labelPoint χ b) =
            if χ.colour i = true then b i else -b i) ∧
        F48.gammaJV χ = F16.gammaC χ ∧
          ∃ (Φ : Finset (B →₀ ℝ) × Set W → Finset (F16.CPFVtx B)),
            ((∀ f ∈ F48.gammaJV χ,
                  ∀ (v : W),
                    Φ (f, PRINTBR.coset v (P3P214N.Wbar cs χ f)) = Printed.pointsFace χ f (v * χ.prod false)) ∧
                Set.BijOn Φ (P1B.cpfJV cs χ) ↑(F16.cpf cs χ) ∧
                  (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, Φ x ⊆ Φ y ↔ P1B.LeJV x y) ∧
                    ∀ (u : W),
                      ∀ x ∈ P1B.cpfJV cs χ,
                        (x.1, PRINTBR.coset u x.2) ∈ P1B.cpfJV cs χ ∧
                          Φ (x.1, PRINTBR.coset u x.2) = Finset.image (F16.act cs u) (Φ x)) ∧
              (∀ x ∈ P1B.cpfJV cs χ,
                  P1C.srJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (P1C.srJV χ x) = Finset.image (P1C.Fpt χ) (Φ x)) ∧
                (Set.BijOn (fun (s : Finset (F16.CPFVtx B)) ↦ Finset.image P1C.negV s) ↑(F16.cpf cs χ)
                      ↑(F16.cpf cs (P1C.swapC χ)) ∧
                    (∀ (u : W) (s : Finset (F16.CPFVtx B)),
                        Finset.image P1C.negV (Finset.image (F16.act cs u) s) =
                          Finset.image (F16.act cs u) (Finset.image P1C.negV s)) ∧
                      ∀ x ∈ P1B.cpfJV cs χ,
                        P1C.sJV χ x ∈ P1B.cpfJV cs χ ∧
                          Finset.image P1C.negV (Φ (P1C.sJV χ x)) =
                            Finset.image (P1C.Fpt (P1C.swapC χ)) (Finset.image P1C.negV (Φ x))) ∧
                  ∀ (w : W),
                    (∃ (Θ : Finset (B →₀ ℝ) × Set W → Finset (F16.AtomOf (F16.CPFVtx B))),
                        Set.BijOn Θ
                            {x : Finset (B →₀ ℝ) × Set W |
                              x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x}
                            ↑(F16.Kfw cs χ F16.Refl.SR w) ∧
                          ∀
                            x ∈
                              {x : Finset (B →₀ ℝ) × Set W |
                                x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x},
                            ∀
                              y ∈
                                {x : Finset (B →₀ ℝ) × Set W |
                                  x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x},
                              P1B.LeJV x y ↔ Θ x ⊆ Θ y) ∧
                      ∃ (Θ : Finset (B →₀ ℝ) × Set W → Finset (F16.AtomOf (F16.CPFVtx B))),
                        Set.BijOn Θ
                            {x : Finset (B →₀ ℝ) × Set W |
                              x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, PRINTBR.coset w x.2) = x}
                            ↑(F16.Kfw cs (P1C.swapC χ) F16.Refl.SR w) ∧
                          ∀
                            x ∈
                              {x : Finset (B →₀ ℝ) × Set W |
                                x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, PRINTBR.coset w x.2) = x},
                            ∀
                              y ∈
                                {x : Finset (B →₀ ℝ) × Set W |
                                  x ∈ P1B.cpfJV cs χ ∧ P1C.sJV χ (x.1, PRINTBR.coset w x.2) = x},
                              P1B.LeJV x y ↔ Θ x ⊆ Θ y
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C.sJV`](VERIFY-DEFINITIONS-3.md#def-p1c-sjv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F48.gammaJV`](VERIFY-DEFINITIONS-2.md#def-f48-gammajv), [`P1C.negV`](VERIFY-DEFINITIONS-3.md#def-p1c-negv), [`PRINTBR.coset`](VERIFY-DEFINITIONS-3.md#def-printbr-coset), [`P1B.LeJV`](VERIFY-DEFINITIONS-3.md#def-p1b-lejv), [`Printed.pointsFace`](VERIFY-DEFINITIONS-3.md#def-printed-pointsface), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`P1C.Fpt`](VERIFY-DEFINITIONS-3.md#def-p1c-fpt), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`Printed.labelPoint`](VERIFY-DEFINITIONS-3.md#def-printed-labelpoint), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`P3P214N.Wbar`](VERIFY-DEFINITIONS-3.md#def-p3p214n-wbar), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`P1C.srJV`](VERIFY-DEFINITIONS-3.md#def-p1c-srjv), [`P1C.swapC`](VERIFY-DEFINITIONS-3.md#def-p1c-swapc), [`P1B.cpfJV`](VERIFY-DEFINITIONS-3.md#def-p1b-cpfjv), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

```text
'ClusterFan.Remark_5_9_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/P3p214n.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-g"></a>
**Lean theorem** `ClusterFan.Remark_5_9_g` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_g : FCJOINE.UNIT_FCJOINE

def FCJOINE.UNIT_FCJOINE : Prop :=
FCJOINE.CHAR ∧
  FCJOINE.KAPPA ∧
    FCJOINE.CUTS ∧
      FCJOINE.QUOTK ∧
        FCJOINE.CUTOPS ∧
          FCJOINE.PATHEV ∧
            FCJOINE.LABEL ∧
              FCJOINE.STARK ∧
                FCJOINE.PAIRP ∧
                  FCJOINE.LAMTWO ∧
                    FCJOINE.EXCHP ∧
                      FCJOINE.TAUC ∧
                        FCJOINE.UVDET ∧
                          FCJOINE.UVATWO ∧
                            FCJOINE.WEDGE ∧
                              FCJOINE.BOTHROT ∧
                                FCJOINE.BALANCED ∧
                                  FCJOINE.SRCMAPS ∧
                                    FCJOINE.LINKSPH ∧
                                      FCJOINE.COMPR ∧
                                        FCJOINE.SMALLS ∧
                                          FCJOINE.LABTWF ∧
                                            FCJOINE.TABLEFT ∧
                                              FCJOINE.TABRIGHT ∧
                                                FCJOINE.FUSSHOM ∧
                                                  FCJOINE.FUSSTWO ∧
                                                    FCJOINE.RANKTWO ∧
                                                      FCJOINE.REALSH ∧
                                                        FCJOINE.POSN ∧
                                                          FCJOINE.SIGNCNT ∧
                                                            FCJOINE.DELPARK ∧ FCJOINE.ALLLINKS ∧ FCJOINE.LINMAPS
```

Definitions of the project: [`FCJOINE.COMPR`](VERIFY-DEFINITIONS-2.md#def-fcjoine-compr), [`FCJOINE.LABEL`](VERIFY-DEFINITIONS-2.md#def-fcjoine-label), [`FCJOINE.PAIRP`](VERIFY-DEFINITIONS-2.md#def-fcjoine-pairp), [`FCJOINE.PATHEV`](VERIFY-DEFINITIONS-2.md#def-fcjoine-pathev), [`FCJOINE.LAMTWO`](VERIFY-DEFINITIONS-2.md#def-fcjoine-lamtwo), [`FCJOINE.SRCMAPS`](VERIFY-DEFINITIONS-2.md#def-fcjoine-srcmaps), [`FCJOINE.UVATWO`](VERIFY-DEFINITIONS-2.md#def-fcjoine-uvatwo), [`FCJOINE.SIGNCNT`](VERIFY-DEFINITIONS-2.md#def-fcjoine-signcnt), [`FCJOINE.UVDET`](VERIFY-DEFINITIONS-2.md#def-fcjoine-uvdet), [`FCJOINE.CUTS`](VERIFY-DEFINITIONS-2.md#def-fcjoine-cuts), [`FCJOINE.LINKSPH`](VERIFY-DEFINITIONS-2.md#def-fcjoine-linksph), [`FCJOINE.BOTHROT`](VERIFY-DEFINITIONS-2.md#def-fcjoine-bothrot), [`FCJOINE.TAUC`](VERIFY-DEFINITIONS-2.md#def-fcjoine-tauc), [`FCJOINE.WEDGE`](VERIFY-DEFINITIONS-2.md#def-fcjoine-wedge), [`FCJOINE.POSN`](VERIFY-DEFINITIONS-2.md#def-fcjoine-posn), [`FCJOINE.STARK`](VERIFY-DEFINITIONS-2.md#def-fcjoine-stark), [`FCJOINE.QUOTK`](VERIFY-DEFINITIONS-2.md#def-fcjoine-quotk), [`FCJOINE.DELPARK`](VERIFY-DEFINITIONS-2.md#def-fcjoine-delpark), [`FCJOINE.LINMAPS`](VERIFY-DEFINITIONS-2.md#def-fcjoine-linmaps).

```text
'ClusterFan.Remark_5_9_g' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-remark-5-9-h"></a>
**Lean theorem** `ClusterFan.Remark_5_9_h` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Remark_5_9_h : REM8.UNIT_REM8

def REM8.UNIT_REM8 : Prop :=
REM8.LABELS ∧
  REM8.WINLIFT ∧
    REM8.FANTEXT ∧
      REM8.LINKFAN ∧
        REM8.CSEQ ∧
          REM8.BRACKET ∧
            REM8.NUMF ∧
              REM8.DIH1 ∧
                REM8.FLATFIX ∧
                  REM8.FACES ∧
                    REM8.PERMREM ∧
                      REM8.GAUGE ∧
                        REM8.HALFTURN ∧
                          REM8.OCTAGON ∧
                            REM8.TYPEA3 ∧
                              REM8.REALROOT ∧
                                REM8.COORDS ∧
                                  REM8.HEIGHT ∧
                                    REM8.BIPART ∧
                                      REM8.DIHM ∧
                                        REM8.MPLACES ∧
                                          REM8.FELTS ∧
                                            REM8.LINKS ∧
                                              REM8.DETER ∧
                                                REM8.CUTSPACES ∧
                                                  REM8.LAURENT ∧
                                                    REM8.COORD ∧
                                                      REM8.TWOWEIGHTS ∧
                                                        REM8.MINIMA ∧
                                                          REM8.TSTAR ∧ REM8.ALEX ∧ REM8.HCM ∧ REM8.FLATW ∧ REM8.UNIQ
```

Definitions of the project: [`REM8.CSEQ`](VERIFY-DEFINITIONS-3.md#def-rem8-cseq), [`REM8.COORDS`](VERIFY-DEFINITIONS-3.md#def-rem8-coords), [`REM8.MINIMA`](VERIFY-DEFINITIONS-3.md#def-rem8-minima), [`REM8.PERMREM`](VERIFY-DEFINITIONS-3.md#def-rem8-permrem), [`REM8.LAURENT`](VERIFY-DEFINITIONS-3.md#def-rem8-laurent), [`REM8.DETER`](VERIFY-DEFINITIONS-3.md#def-rem8-deter), [`REM8.CUTSPACES`](VERIFY-DEFINITIONS-3.md#def-rem8-cutspaces), [`REM8.BRACKET`](VERIFY-DEFINITIONS-3.md#def-rem8-bracket), [`REM8.HEIGHT`](VERIFY-DEFINITIONS-3.md#def-rem8-height), [`REM8.NUMF`](VERIFY-DEFINITIONS-3.md#def-rem8-numf), [`REM8.LINKFAN`](VERIFY-DEFINITIONS-3.md#def-rem8-linkfan), [`REM8.HCM`](VERIFY-DEFINITIONS-3.md#def-rem8-hcm), [`REM8.COORD`](VERIFY-DEFINITIONS-3.md#def-rem8-coord), [`REM8.FELTS`](VERIFY-DEFINITIONS-3.md#def-rem8-felts), [`REM8.FLATFIX`](VERIFY-DEFINITIONS-3.md#def-rem8-flatfix), [`REM8.MPLACES`](VERIFY-DEFINITIONS-3.md#def-rem8-mplaces), [`REM8.ALEX`](VERIFY-DEFINITIONS-3.md#def-rem8-alex), [`REM8.UNIQ`](VERIFY-DEFINITIONS-3.md#def-rem8-uniq), [`REM8.LINKS`](VERIFY-DEFINITIONS-3.md#def-rem8-links), [`REM8.BIPART`](VERIFY-DEFINITIONS-3.md#def-rem8-bipart), [`REM8.TWOWEIGHTS`](VERIFY-DEFINITIONS-3.md#def-rem8-twoweights), [`REM8.LABELS`](VERIFY-DEFINITIONS-3.md#def-rem8-labels), [`REM8.TSTAR`](VERIFY-DEFINITIONS-3.md#def-rem8-tstar), [`REM8.GAUGE`](VERIFY-DEFINITIONS-3.md#def-rem8-gauge).

```text
'ClusterFan.Remark_5_9_h' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 5.16

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-5-16). Status: formal proof.

<a id="thm-clusterfan-corollary-5-10"></a>
**Lean theorem** `ClusterFan.Corollary_5_10` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_5_10 : FANREAL.UNIT_FANREAL
```

This is the same proposition as in `ClusterFan.Lemma_5_7`: [statement](#thm-clusterfan-lemma-5-7).

```text
'ClusterFan.Corollary_5_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanreal.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 6.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-1). Status: formal proof.

<a id="thm-clusterfan-theorem-11-1"></a>
**Lean theorem** `ClusterFan.Theorem_11_1` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_1 : VIII11J.UNIT_VIII11J
```

This is the same proposition as in `ClusterFan.Definition_11_5_c`: [statement](#thm-clusterfan-definition-11-5-c).

```text
'ClusterFan.Theorem_11_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11j.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 6.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-2). Status: formal proof.

Note: part (2) of the earlier lemma.

- `ClusterFan.Lemma_11_7`: [statement](#thm-clusterfan-lemma-11-7).

## Theorem 6.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-3). Status: formal proof.

- `ClusterFan.Theorem_11_16`: [statement](#thm-clusterfan-theorem-11-16).

## Corollary 6.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-4). Status: formal proof.

<a id="thm-clusterfan-corollary-11-17"></a>
**Lean theorem** `ClusterFan.Corollary_11_17` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_17 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Corollary_11_17' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 6.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-5). Status: formal proof.

Note: the coefficients 1 and c_e >= 0: Exchange_lemma.

<a id="thm-clusterfan-lemma-11-20"></a>
**Lean theorem** `ClusterFan.Lemma_11_20` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_20 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Lemma_11_20' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Exchange_lemma`: [statement](#thm-clusterfan-exchange-lemma).

## Lemma 6.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-6). Status: formal proof.

<a id="thm-clusterfan-lemma-11-21"></a>
**Lean theorem** `ClusterFan.Lemma_11_21` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_21 : VIII11M.UNIT_VIII11M
```

This is the same proposition as in `ClusterFan.Lemma_11_3`: [statement](#thm-clusterfan-lemma-11-3).

```text
'ClusterFan.Lemma_11_21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11m.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 6.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-6-7). Status: formal proof.

<a id="thm-clusterfan-proposition-11-22"></a>
**Lean theorem** `ClusterFan.Proposition_11_22` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_22 : VIII11C.UNIT_VIII11C
```

This is the same proposition as in `ClusterFan.Lemma_11_9`: [statement](#thm-clusterfan-lemma-11-9).

```text
'ClusterFan.Proposition_11_22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) = -F16.simpleRoot (st i)`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11c.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 7.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-1). Status: formal proof.

<a id="thm-clusterfan-lemma-6-1"></a>
**Lean theorem** `ClusterFan.Lemma_6_1` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_1 : FANFIX.UNIT_FANFIX

def FANFIX.UNIT_FANFIX : Prop :=
∀ (U ι Θ : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] [inst_3 : Group Θ]
  [Finite Θ] [inst_5 : MulAction Θ ι] (σ : Θ →* Module.End ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)),
  F74.IsCompleteFan ⊤ ρ Φ →
    (∀ (θ : Θ) (v : ι), {v} ∈ Φ → ρ (θ • v) = (σ θ) (ρ v)) →
      (∀ (θ : Θ), ∀ c ∈ Φ, Finset.image (fun (v : ι) ↦ θ • v) c ∈ Φ) →
        (∀ (a : Finset ι), a ∈ ROTCM.atomsS Φ (FANFIX.maps Θ ι) ↔ a ∈ Φ ∧ ∃ (v : ι), ↑a = MulAction.orbit Θ v) ∧
          ((∀ (s : Finset ι),
                (s ∈ Φ ∧ ∀ (θ : Θ), Finset.image (fun (v : ι) ↦ θ • v) s = s) ↔
                  ∃ S ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι), S.biUnion F16.AtomOf.val = s) ∧
              ∀ S ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι),
                ∀ S' ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι),
                  S.biUnion F16.AtomOf.val ⊆ S'.biUnion F16.AtomOf.val ↔ S ⊆ S') ∧
            F74.IsCompleteFan (⨅ (θ : Θ), (σ θ - 1).ker) (F74.orbitSum ρ) (ROTCM.orbitS Φ (FANFIX.maps Θ ι)) ∧
              ∀ A ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι),
                ∀ A' ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι),
                  F74.coneOf (F74.orbitSum ρ) A = F74.coneOf (F74.orbitSum ρ) A' → A = A'
```

Definitions of the project: [`ROTCM.atomsS`](VERIFY-DEFINITIONS.md#def-rotcm-atomss), [`FANFIX.maps`](VERIFY-DEFINITIONS-2.md#def-fanfix-maps), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

```text
'ClusterFan.Lemma_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite Θ`, `F74.IsCompleteFan ⊤ ρ Φ`, `∀ (θ : Θ) (v : ι), {v} ∈ Φ → ρ (θ • v) = (σ θ) (ρ v)`, `∀ (θ : Θ), ∀ c ∈ Φ, Finset.image (fun (v : ι) ↦ θ • v) c ∈ Φ`.

The proof is in `Library/Steps/Fanfix.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 7.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-2). Status: formal proof.

<a id="thm-clusterfan-proposition-6-2"></a>
**Lean theorem** `ClusterFan.Proposition_6_2` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_6_2 : FANGAPA.P62

def FANGAPA.P62 : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
      F74.IsDecoration Q.cs Q.chi k →
        (∃ (R : Equiv.Perm (REFLX.Vt Q)) (S : Equiv.Perm (REFLX.Vt Q)),
            (∀ (v : REFLX.Vt Q), ↑(R v) = F16.Rx Q.chi ↑v) ∧
              (∀ (v : REFLX.Vt Q), ↑(S v) = F16.Sx Q.chi ↑v) ∧
                ∀ (m : ℤ) (w : Q.G),
                  (∀ (b : Bool), FANGAPA.IsInd Q k (m, false, w) b (REFLX.mp Q (R ^ m) w)) ∧
                    FANGAPA.IsInd Q k (m, true, w) false (REFLX.mp Q (R ^ m * S) w) ∧
                      FANGAPA.IsInd Q k (m, true, w) true (REFLX.mp Q (R ^ m * (R⁻¹ * S)) w)) ∧
          ∀ A ⊆ F19.roots Q.cs,
            ∀ (H : Set (ℤ × Bool × Q.G)) (T : ℤ × Bool × Q.G → Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B),
              (∀ p ∈ H, ∀ (b : Bool), FANGAPA.IsInd Q k p b (T p b)) →
                ∃ (Φ : Finset (Finset (F16.AtomOf (F74.XiVtx Q.B)))) (P : Bool → Finset (F16.AtomOf (F74.XiVtx Q.B))),
                  F74.IsCompleteFan (FANGAPA.fixUZ Q.chi (R3EVEN.flat Q.M A) H) (F74.orbitSum (F74.xiRay Q.chi k)) Φ ∧
                    Disjoint (P false) (P true) ∧
                      P false ∪ P true = F16.verts Φ ∧
                        ∀ (b : Bool),
                          F16.SimpIso (F1.induced Φ (P b))
                              (ROTCM.orbitS (ROTCM.cpfOn Q.cs Q.chi (R3EVEN.flat Q.M A))
                                ((fun (p : ℤ × Bool × Q.G) ↦ T p b) '' H)) ∧
                            F1.induced Φ (P b) =
                                Finset.image (Finset.map (F74.RowIso.atomEmb b))
                                  (ROTCM.orbitS (ROTCM.cpfOn Q.cs Q.chi (R3EVEN.flat Q.M A))
                                    ((fun (p : ℤ × Bool × Q.G) ↦ T p b) '' H)) ∧
                              P b =
                                  Finset.map (F74.RowIso.atomEmb b)
                                    (F16.verts
                                      (ROTCM.orbitS (ROTCM.cpfOn Q.cs Q.chi (R3EVEN.flat Q.M A))
                                        ((fun (p : ℤ × Bool × Q.G) ↦ T p b) '' H))) ∧
                                ∀ (O : F16.AtomOf (F16.CPFVtx Q.B)),
                                  F74.orbitSum (F74.xiRay Q.chi k) ((F74.RowIso.atomEmb b) O) =
                                    ∑ v ∈ O.val, F74.xiRay Q.chi k { half := b, vtx := v }
```

Definitions of the project: [`F19.roots`](VERIFY-DEFINITIONS-2.md#def-f19-roots), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANGAPA.IsInd`](VERIFY-DEFINITIONS-2.md#def-fangapa-isind), [`REFLX.Vt`](VERIFY-DEFINITIONS.md#def-reflx-vt), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANGAPA.fixUZ`](VERIFY-DEFINITIONS-2.md#def-fangapa-fixuz), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`REFLX.mp`](VERIFY-DEFINITIONS.md#def-reflx-mp), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsFundamentalWeights Q.M ω`, `F74.IsDecoration Q.cs Q.chi k`.

The proof is in `Library/Steps/Fangapa.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 7.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-3). Status: formal proof.

<a id="thm-clusterfan-theorem-6-3-a"></a>
**Lean theorem** `ClusterFan.Theorem_6_3_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_6_3_a : FANIND.REFL

def FANIND.REFL : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
      F74.IsDecoration Q.cs Q.chi k →
        ∀ (D : Set Q.G) (w : Q.G),
          (∀ y ∈ ROTCM.fixSet Q.cs D, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ ROTCM.fixSet Q.cs D) →
            (F74.IsCompleteFan (FANIND.fixU Q.chi D {(0, true, w)}) (F74.orbitSum (F74.xiRay Q.chi k))
                  (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) ∧
                Module.finrank ℝ ↥(FANIND.fixU Q.chi D {(0, true, w)}) = Module.finrank ℝ ↥(FANIND.sqFix Q.cs D w) ∧
                  Disjoint (F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) false)
                      (F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) true) ∧
                    F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) false ∪
                          F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) true =
                        F16.verts (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) ∧
                      ∀ (b : Bool),
                        F1.induced (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)})
                            (F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) b) =
                          Finset.image (Finset.map (F74.RowIso.atomEmb b))
                            (FANIND.KY Q.cs Q.chi D (if b = true then F16.Refl.SR else F16.Refl.S) w)) ∧
              ((∀ (i : ℤ),
                    Nonempty
                      (F1.homology (FANIND.KY Q.cs Q.chi D F16.Refl.S w) i ≃ₗ[ℤ]
                        F1.cohomology (FANIND.KY Q.cs Q.chi D F16.Refl.SR w)
                          (↑(Module.finrank ℝ ↥(FANIND.sqFix Q.cs D w)) - 2 - i))) ∧
                  LCTRE.rchi (FANIND.KY Q.cs Q.chi D F16.Refl.S w) =
                    (-1) ^ Module.finrank ℝ ↥(ROTCM.fixSet Q.cs D) *
                      LCTRE.rchi (FANIND.KY Q.cs Q.chi D F16.Refl.SR w)) ∧
                ∀ (u : Q.G),
                  u * w = w * u →
                    (∀ y ∈ ROTCM.fixSet Q.cs D,
                        ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) y ∈ ROTCM.fixSet Q.cs D) →
                      (∀ z ∈ FANIND.fixU Q.chi D {(0, true, w)},
                          (L90SPH.cAct Q.cs u) z ∈ FANIND.fixU Q.chi D {(0, true, w)}) ∧
                        (∀ (z z' : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)),
                            L90SPH.cForm Q.M ((L90SPH.cAct Q.cs u) z) ((L90SPH.cAct Q.cs u) z') =
                              L90SPH.cForm Q.M z z') ∧
                          Finset.image (Finset.image (L90SPH.xiAtomAct Q.cs u))
                                (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) =
                              FANIND.TR Q.cs Q.chi ω k D {(0, true, w)} ∧
                            (∀ (b : Bool),
                                Finset.image (L90SPH.xiAtomAct Q.cs u)
                                    (F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) b) =
                                  F74.halfAtoms (FANIND.TR Q.cs Q.chi ω k D {(0, true, w)}) b) ∧
                              ∀ (A : F16.AtomOf (F74.XiVtx Q.B)),
                                F74.orbitSum (F74.xiRay Q.chi k) (L90SPH.xiAtomAct Q.cs u A) =
                                  (L90SPH.cAct Q.cs u) (F74.orbitSum (F74.xiRay Q.chi k) A)
```

Definitions of the project: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANIND.TR`](VERIFY-DEFINITIONS-2.md#def-fanind-tr), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FANIND.sqFix`](VERIFY-DEFINITIONS-2.md#def-fanind-sqfix), [`L90SPH.cAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-cact), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`L90SPH.xiAtomAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiatomact), [`F74.halfAtoms`](VERIFY-DEFINITIONS-2.md#def-f74-halfatoms), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`L90SPH.cForm`](VERIFY-DEFINITIONS-2.md#def-l90sph-cform), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`FANIND.fixU`](VERIFY-DEFINITIONS-2.md#def-fanind-fixu), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd), [`FANIND.KY`](VERIFY-DEFINITIONS-2.md#def-fanind-ky).

```text
'ClusterFan.Theorem_6_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsFundamentalWeights Q.M ω`, `F74.IsDecoration Q.cs Q.chi k`, `∀ y ∈ ROTCM.fixSet Q.cs D, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ ROTCM.fixSet Q.cs D`.

The proof is in `Library/Steps/Fanind.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-6-3-b"></a>
**Lean theorem** `ClusterFan.Theorem_6_3_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_6_3_b : JOIN68.VIII_6_3

def JOIN68.VIII_6_3 : Prop :=
∀ (Q : F18.CoxFactor) (D : Set Q.G) (w : Q.G),
  (∀ y ∈ ROTCM.fixSet Q.cs D, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ ROTCM.fixSet Q.cs D) →
    ∀ (K₁ K₂ : Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B)))),
      K₁ = FANIND.KY Q.cs Q.chi D F16.Refl.S w →
        K₂ = FANIND.KY Q.cs Q.chi D F16.Refl.SR w →
          ∀ (d : ℕ),
            d = Module.finrank ℝ ↥(FANIND.sqFix Q.cs D w) →
              (∃ (U : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) (ρ :
                  F16.AtomOf (F74.XiVtx Q.B) → (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) (Φ :
                  Finset (Finset (F16.AtomOf (F74.XiVtx Q.B)))) (P₁ : Finset (F16.AtomOf (F74.XiVtx Q.B))) (P₂ :
                  Finset (F16.AtomOf (F74.XiVtx Q.B))),
                  (F74.IsCompleteFan U ρ Φ ∧
                      Module.finrank ℝ ↥U = d ∧
                        Disjoint P₁ P₂ ∧
                          P₁ ∪ P₂ = F16.verts Φ ∧
                            F1.induced Φ P₁ = Finset.image (Finset.map (F74.RowIso.atomEmb false)) K₁ ∧
                              F1.induced Φ P₂ = Finset.image (Finset.map (F74.RowIso.atomEmb true)) K₂) ∧
                    ∀ (u : Q.G),
                      u * w = w * u →
                        (∀ y ∈ ROTCM.fixSet Q.cs D,
                            ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) y ∈ ROTCM.fixSet Q.cs D) →
                          (∀ z ∈ U, (L90SPH.cAct Q.cs u) z ∈ U) ∧
                            (∀ (z z' : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)),
                                L90SPH.cForm Q.M ((L90SPH.cAct Q.cs u) z) ((L90SPH.cAct Q.cs u) z') =
                                  L90SPH.cForm Q.M z z') ∧
                              Finset.image (Finset.image (L90SPH.xiAtomAct Q.cs u)) Φ = Φ ∧
                                Finset.image (L90SPH.xiAtomAct Q.cs u) P₁ = P₁ ∧
                                  Finset.image (L90SPH.xiAtomAct Q.cs u) P₂ = P₂ ∧
                                    ∀ (A : F16.AtomOf (F74.XiVtx Q.B)),
                                      ρ (L90SPH.xiAtomAct Q.cs u A) = (L90SPH.cAct Q.cs u) (ρ A)) ∧
                LCTRE.rchi K₁ = (-1) ^ Module.finrank ℝ ↥(ROTCM.fixSet Q.cs D) * LCTRE.rchi K₂ ∧
                  ∀ (i j : ℤ),
                    j = ↑d - 2 - i →
                      ∃ (e : F1.homology K₁ i ≃ₗ[ℤ] F1.cohomology K₂ j),
                        ∀ (u : Q.G),
                          u * w = w * u →
                            (∀ y ∈ ROTCM.fixSet Q.cs D,
                                ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) y ∈ ROTCM.fixSet Q.cs D) →
                              (Finset.image (Finset.image (P6KCONJ.atomAct Q.cs u)) K₁ = K₁ ∧
                                  Finset.image (Finset.image (P6KCONJ.atomAct Q.cs u)) K₂ = K₂) ∧
                                ∃ (hs :
                                  ∀ y ∈ FANIND.sqFix Q.cs D w,
                                    ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) y ∈ FANIND.sqFix Q.cs D w)
                                  (δ : ℤ),
                                  (δ = 1 ∨ δ = -1) ∧
                                    FANEQV.dt (FANIND.sqFix Q.cs D w)
                                          ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) hs =
                                        ↑δ ∧
                                      ∃ (U : F1.homology K₁ i →ₗ[ℤ] F1.homology K₁ i) (U' :
                                        F1.cohomology K₂ j →ₗ[ℤ] F1.cohomology K₂ j),
                                        (∀ (z : ↥(F1.bd K₁ i (i - 1)).ker),
                                            ∃ (z' : ↥(F1.bd K₁ i (i - 1)).ker),
                                              ↑z' = (FANEQV.push K₁ i (P6KCONJ.atomAct Q.cs u)) ↑z ∧
                                                U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
                                          (∀ (φ : ↥(F1.cobd K₂ j (j + 1)).ker),
                                              ∃ (φ' : ↥(F1.cobd K₂ j (j + 1)).ker),
                                                ↑φ' = ↑φ ∘ₗ FANEQV.push K₂ j (P6KCONJ.atomAct Q.cs u⁻¹) ∧
                                                  U' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
                                            ∀ (x : F1.homology K₁ i), e (U x) = δ • U' (e x)
```

Definitions of the project: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`FANEQV.dt`](VERIFY-DEFINITIONS-2.md#def-faneqv-dt), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FANEQV.push`](VERIFY-DEFINITIONS.md#def-faneqv-push), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FANIND.sqFix`](VERIFY-DEFINITIONS-2.md#def-fanind-sqfix), [`L90SPH.cAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-cact), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`L90SPH.xiAtomAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiatomact), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`L90SPH.cForm`](VERIFY-DEFINITIONS-2.md#def-l90sph-cform), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`P6KCONJ.atomAct`](VERIFY-DEFINITIONS-3.md#def-p6kconj-atomact), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`F74.RowIso.atomEmb`](VERIFY-DEFINITIONS-2.md#def-f74-rowiso-atomemb), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd), [`FANIND.KY`](VERIFY-DEFINITIONS-2.md#def-fanind-ky).

```text
'ClusterFan.Theorem_6_3_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `∀ y ∈ ROTCM.fixSet Q.cs D, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ ROTCM.fixSet Q.cs D`, `K₁ = FANIND.KY Q.cs Q.chi D F16.Refl.S w`, `K₂ = FANIND.KY Q.cs Q.chi D F16.Refl.SR w`, `d = Module.finrank ℝ ↥(FANIND.sqFix Q.cs D w)`.

The proof is in `Library/Steps/Join68.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-6-3-c"></a>
**Lean theorem** `ClusterFan.Theorem_6_3_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_6_3_c : FANEQK.UNIT_FANEQK

def FANEQK.UNIT_FANEQK : Prop :=
∀ (Q : F18.CoxFactor) (D : Set Q.G) (w : Q.G),
  (∀ y ∈ ROTCM.fixSet Q.cs D, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ ROTCM.fixSet Q.cs D) →
    ∀ (K₁ K₂ : Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B)))),
      K₁ = FANIND.KY Q.cs Q.chi D F16.Refl.S w →
        K₂ = FANIND.KY Q.cs Q.chi D F16.Refl.SR w →
          ∀ (i j : ℤ),
            j = ↑(Module.finrank ℝ ↥(FANIND.sqFix Q.cs D w)) - 2 - i →
              ∃ (e : F1.homology K₁ i ≃ₗ[ℤ] F1.cohomology K₂ j),
                ∀ (u : Q.G),
                  u * w = w * u →
                    (∀ y ∈ ROTCM.fixSet Q.cs D,
                        ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) y ∈ ROTCM.fixSet Q.cs D) →
                      (Finset.image (Finset.image (P6KCONJ.atomAct Q.cs u)) K₁ = K₁ ∧
                          Finset.image (Finset.image (P6KCONJ.atomAct Q.cs u)) K₂ = K₂) ∧
                        ∃ (hs :
                          ∀ y ∈ FANIND.sqFix Q.cs D w,
                            ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) y ∈ FANIND.sqFix Q.cs D w)
                          (δ : ℤ),
                          (δ = 1 ∨ δ = -1) ∧
                            FANEQV.dt (FANIND.sqFix Q.cs D w) ((F16.CoxeterSystem.geometricRepresentation Q.cs) u)
                                  hs =
                                ↑δ ∧
                              ∃ (U : F1.homology K₁ i →ₗ[ℤ] F1.homology K₁ i) (U' :
                                F1.cohomology K₂ j →ₗ[ℤ] F1.cohomology K₂ j),
                                (∀ (z : ↥(F1.bd K₁ i (i - 1)).ker),
                                    ∃ (z' : ↥(F1.bd K₁ i (i - 1)).ker),
                                      ↑z' = (FANEQV.push K₁ i (P6KCONJ.atomAct Q.cs u)) ↑z ∧
                                        U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
                                  (∀ (φ : ↥(F1.cobd K₂ j (j + 1)).ker),
                                      ∃ (φ' : ↥(F1.cobd K₂ j (j + 1)).ker),
                                        ↑φ' = ↑φ ∘ₗ FANEQV.push K₂ j (P6KCONJ.atomAct Q.cs u⁻¹) ∧
                                          U' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
                                    ∀ (x : F1.homology K₁ i), e (U x) = δ • U' (e x)
```

Definitions of the project: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`FANEQV.dt`](VERIFY-DEFINITIONS-2.md#def-faneqv-dt), [`FANEQV.push`](VERIFY-DEFINITIONS.md#def-faneqv-push), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FANIND.sqFix`](VERIFY-DEFINITIONS-2.md#def-fanind-sqfix), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P6KCONJ.atomAct`](VERIFY-DEFINITIONS-3.md#def-p6kconj-atomact), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd), [`FANIND.KY`](VERIFY-DEFINITIONS-2.md#def-fanind-ky).

```text
'ClusterFan.Theorem_6_3_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `∀ y ∈ ROTCM.fixSet Q.cs D, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ ROTCM.fixSet Q.cs D`, `K₁ = FANIND.KY Q.cs Q.chi D F16.Refl.S w`, `K₂ = FANIND.KY Q.cs Q.chi D F16.Refl.SR w`, `j = ↑(Module.finrank ℝ ↥(FANIND.sqFix Q.cs D w)) - 2 - i`.

The proof is in `Library/Steps/Faneqk.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 7.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-4). Status: formal proof.

<a id="thm-clusterfan-corollary-6-4-a"></a>
**Lean theorem** `ClusterFan.Corollary_6_4_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_4_a : FANWEDGE.UNIT_FANWEDGE

def FANWEDGE.UNIT_FANWEDGE : Prop :=
∀ (Q : F18.CoxFactor) (w : Q.G),
  ∃ (k : ℕ),
    ∀ (F : F16.Refl),
      ↑k = |LCTRE.rchi (F16.Kfw Q.cs Q.chi F w)| ∧
        (SG2.rJ Q F w = 0 → F16.Kfw Q.cs Q.chi F w = {∅} ∧ k = 1) ∧
          Nonempty
            (ContinuousMap.HomotopyEquiv (P7C55S.Realization (F16.Kfw Q.cs Q.chi F w))
              (P7C55S.SphereWedge (SG2.rJ Q F w - 1) k))
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`SG2.rJ`](VERIFY-DEFINITIONS-3.md#def-sg2-rj), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

```text
'ClusterFan.Corollary_6_4_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fanwedge.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-4-b"></a>
**Lean theorem** `ClusterFan.Corollary_6_4_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_4_b : FANREST.SPHERES

def FANREST.SPHERES : Prop :=
∀ (Q : F18.CoxFactor) (w : Q.G),
  ∃ (k : ℕ),
    ∀ (F : F16.Refl),
      Nonempty
        (ContinuousMap.HomotopyEquiv (P7C55S.Realization (F16.Kfw Q.cs Q.chi F w))
          (P7C55S.SphereWedge (SG2.rJ Q F w - 1) k))
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`SG2.rJ`](VERIFY-DEFINITIONS-3.md#def-sg2-rj), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

```text
'ClusterFan.Corollary_6_4_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fanrest.lean`, with a hand proof and a fidelity statement in the comments.

## Example 7.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-5). Status: formal proof.

Note: the comparison with the Springer number and with earlier work quotes the literature and has no Lean theorem.

<a id="thm-clusterfan-example-6-5"></a>
**Lean theorem** `ClusterFan.Example_6_5` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_6_5 : FANJOIN.EX65

def FANJOIN.EX65 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          FANJOIN.IsStar cs st →
            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
              F74.IsDecoration cs χ k →
                {z : (B →₀ ℝ) × (B →₀ ℝ) | FANZETA.conj z = z} = FANREAL.realPart B ∧
                  ({K : Set ((B →₀ ℝ) × (B →₀ ℝ)) | K ∈ FANZETA.cones cs χ ω k ∧ K ⊆ FANREAL.realPart B} =
                        {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ (g : W) (J : Finset B), K = FANREAL.chamberFace cs ω g J} ∧
                      (∀ z ∈ FANREAL.realPart B, ∃ (g : W) (J : Finset B), z ∈ FANREAL.chamberFace cs ω g J) ∧
                        {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                            ∃ A ∈ F16.orbitC (F74.Xi cs χ ω k) (F74.xiT χ 1),
                              K = F74.coneOf (F74.orbitSum (F74.xiRay χ k)) A} =
                          {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                            ∃ (g : W) (J : Finset B), K = FANREAL.chamberFace cs ω g J}) ∧
                    {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                          ∃ (v : F74.XiVtx B),
                            {v} ∈ F74.Xi cs χ ω k ∧ K = F74.coneOf (F74.xiRay χ k) {v} ∧ K ⊆ FANREAL.realPart B} =
                        {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                          ∃ (g : W) (i : B),
                            K =
                              {z : (B →₀ ℝ) × (B →₀ ℝ) |
                                ∃ (t : ℝ),
                                  0 ≤ t ∧
                                    z =
                                      t • (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i), 0)}} ∧
                      (∀ (g : W) (i : B),
                          χ.colour i = false →
                            FANJOIN.cl χ st (0, i)
                                  (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i)) ∈
                                F16.verts (F16.cpf cs χ) ∧
                              {{ half := false,
                                      vtx :=
                                        FANJOIN.cl χ st (0, i)
                                          (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i)) }} ∈
                                  F74.Xi cs χ ω k ∧
                                F74.xiRay χ k
                                    { half := false,
                                      vtx :=
                                        FANJOIN.cl χ st (0, i)
                                          (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i)) } =
                                  (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i), 0)) ∧
                        (∀ (g : W) (i : B),
                            χ.colour i = true →
                              FANJOIN.cl χ st (-1, i)
                                    (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i)) ∈
                                  F16.verts (F16.cpf cs χ) ∧
                                {{ half := true,
                                        vtx :=
                                          FANJOIN.cl χ st (-1, i)
                                            (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i)) }} ∈
                                    F74.Xi cs χ ω k ∧
                                  F74.xiRay χ k
                                      { half := true,
                                        vtx :=
                                          FANJOIN.cl χ st (-1, i)
                                            (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i)) } =
                                    (((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω i), 0)) ∧
                          ∀ (b : Bool),
                            Set.BijOn
                                (fun (A : Finset (F16.AtomOf (F16.CPFVtx B))) ↦
                                  F74.coneOf
                                    (fun (O : F16.AtomOf (F16.CPFVtx B)) ↦
                                      ∑ v ∈ O.val, F74.xiRay χ k { half := b, vtx := v })
                                    A)
                                ↑(F16.Kfw cs χ (if b = true then F16.Refl.SR else F16.Refl.S) 1)
                                {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                                  ∃ (g : W) (J : Finset B),
                                    (∀ i ∈ J, χ.colour i = b) ∧ K = FANREAL.chamberFace cs ω g J} ∧
                              ∀ A ∈ F16.Kfw cs χ (if b = true then F16.Refl.SR else F16.Refl.S) 1,
                                ∀ A' ∈ F16.Kfw cs χ (if b = true then F16.Refl.SR else F16.Refl.S) 1,
                                  A ⊆ A' ↔
                                    F74.coneOf
                                        (fun (O : F16.AtomOf (F16.CPFVtx B)) ↦
                                          ∑ v ∈ O.val, F74.xiRay χ k { half := b, vtx := v })
                                        A ⊆
                                      F74.coneOf
                                        (fun (O : F16.AtomOf (F16.CPFVtx B)) ↦
                                          ∑ v ∈ O.val, F74.xiRay χ k { half := b, vtx := v })
                                        A'
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.realPart`](VERIFY-DEFINITIONS-2.md#def-fanreal-realpart), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANREAL.chamberFace`](VERIFY-DEFINITIONS-2.md#def-fanreal-chamberface), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F74.xiT`](VERIFY-DEFINITIONS-2.md#def-f74-xit), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_6_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANJOIN.IsStar cs st`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 7.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-6). Status: formal proof.

<a id="thm-clusterfan-lemma-6-6-a"></a>
**Lean theorem** `ClusterFan.Lemma_6_6_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_6_a : REFLX.L66

def REFLX.L66 : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] (E : Submodule ℝ U)
  [FiniteDimensional ℝ ↥E] (ρ : ι → U) (Δ : Finset (Finset ι)),
  F74.IsCompleteFan E ρ Δ →
    ∀ (P₁ P₂ : Finset ι),
      Disjoint P₁ P₂ →
        F16.verts Δ = P₁ ∪ P₂ →
          ∀ (n₁ n₂ : ℤ),
            n₁ + n₂ ≤ ↑(Module.finrank ℝ ↥E) →
              (∀ s ∈ F1.induced Δ P₁, ↑s.card ≤ n₁) →
                (∀ s ∈ F1.induced Δ P₂, ↑s.card ≤ n₂) →
                  n₁ + n₂ = ↑(Module.finrank ℝ ↥E) ∧
                    (F1.IsPure (F1.induced Δ P₁) ∧ F1.dim (F1.induced Δ P₁) = n₁ - 1 ∧ F1.IsCM (F1.induced Δ P₁)) ∧
                      F1.IsPure (F1.induced Δ P₂) ∧ F1.dim (F1.induced Δ P₂) = n₂ - 1 ∧ F1.IsCM (F1.induced Δ P₂)
```

Definitions of the project: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced).

```text
'ClusterFan.Lemma_6_6_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ ↥E`, `F74.IsCompleteFan E ρ Δ`, `Disjoint P₁ P₂`, `F16.verts Δ = P₁ ∪ P₂`, `n₁ + n₂ ≤ ↑(Module.finrank ℝ ↥E)`, `∀ s ∈ F1.induced Δ P₁, ↑s.card ≤ n₁`, `∀ s ∈ F1.induced Δ P₂, ↑s.card ≤ n₂`.

The proof is in `Library/Steps/Reflx.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-6-6-b"></a>
**Lean theorem** `ClusterFan.Lemma_6_6_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_6_b : FCJOINE.BALANCED

def FCJOINE.BALANCED : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] (E : Submodule ℝ U)
  [FiniteDimensional ℝ ↥E] (ρ : ι → U) (Δ : Finset (Finset ι)),
  F74.IsCompleteFan E ρ Δ →
    ∀ (P : Bool → Finset ι) (n : Bool → ℤ),
      Disjoint (P false) (P true) →
        F16.verts Δ = P false ∪ P true →
          n false + n true ≤ ↑(Module.finrank ℝ ↥E) →
            (∀ (b : Bool), ∀ s ∈ F1.induced Δ (P b), ↑s.card ≤ n b) →
              n false + n true = ↑(Module.finrank ℝ ↥E) ∧
                ∀ (b : Bool),
                  (F1.IsPure (F1.induced Δ (P b)) ∧
                      F1.dim (F1.induced Δ (P b)) = n b - 1 ∧ F1.IsCM (F1.induced Δ (P b))) ∧
                    (∀ A ∈ F1.induced Δ (P b),
                        Nonempty
                          (ContinuousMap.HomotopyEquiv (P7C55S.Realization (F1.link (F1.induced Δ (P b)) A))
                            (P7C55S.SphereWedge (n b - ↑A.card - 1)
                              (LCTRE.rchi (F1.link (F1.induced Δ (P b)) A)).natAbs))) ∧
                      REM8.IsHCM (F1.induced Δ (P b))
```

Definitions of the project: [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`REM8.IsHCM`](VERIFY-DEFINITIONS.md#def-rem8-ishcm), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

```text
'ClusterFan.Lemma_6_6_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ ↥E`, `F74.IsCompleteFan E ρ Δ`, `Disjoint (P false) (P true)`, `F16.verts Δ = P false ∪ P true`, `n false + n true ≤ ↑(Module.finrank ℝ ↥E)`, `∀ (b : Bool), ∀ s ∈ F1.induced Δ (P b), ↑s.card ≤ n b`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-6-6-c"></a>
**Lean theorem** `ClusterFan.Lemma_6_6_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_6_c : ROTHTY.UNIT_ROTHTY

def ROTHTY.UNIT_ROTHTY : Prop :=
ROTHTY.HALF ∧ ROTHTY.ROWS ∧ ROTHTY.ROWSM ∧ ROTHTY.ROWSM2
```

Definitions of the project: [`ROTHTY.ROWSM`](VERIFY-DEFINITIONS-3.md#def-rothty-rowsm), [`ROTHTY.HALF`](VERIFY-DEFINITIONS-3.md#def-rothty-half), [`ROTHTY.ROWSM2`](VERIFY-DEFINITIONS-3.md#def-rothty-rowsm2).

```text
'ClusterFan.Lemma_6_6_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rothty.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 7.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-7). Status: formal proof.

<a id="thm-clusterfan-lemma-6-7"></a>
**Lean theorem** `ClusterFan.Lemma_6_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_7 : REFLX.L67

def REFLX.L67 : Prop :=
(∀ (Q Q' : F18.CoxFactor) (d : Q.B ≃ Q'.B) (δ : (Q.B →₀ ℝ) →ₗ[ℝ] Q'.B →₀ ℝ) (e : Bool),
    REFLX.IsDiag Q Q' d δ e →
      Q'.chi.order = Q.chi.order ∧
        ∃ (Φ : F16.CPFVtx Q.B → F16.CPFVtx Q'.B),
          REFLX.IsIsoOn (F16.cpf Q.cs Q.chi) (F16.cpf Q'.cs Q'.chi) Φ ∧
            (∀ (x : ℤ × Q.B) (y : Q.B →₀ ℝ) (v : F16.CPFVtx Q.B),
                REFLX.IsVx Q.chi x y v → REFLX.IsVx Q'.chi (x.1 + ↑e.toNat, d x.2) (δ y) (Φ v)) ∧
              ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
                F74.IsDecoration Q.cs Q.chi k →
                  ∀ (k' : (Q'.B →₀ ℝ) → ZMod (2 * (Q'.chi.order + 2))),
                    F74.IsDecoration Q'.cs Q'.chi k' →
                      ∀ (b : Bool),
                        ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
                          F74.xiRay Q'.chi k' { half := b, vtx := Φ v } =
                            (REFLX.dmap Q Q' δ e) (F74.xiRay Q.chi k { half := b, vtx := v })) ∧
  ∀ (Q : F18.CoxFactor) (d : Q.B ≃ Q.B) (δ : (Q.B →₀ ℝ) →ₗ[ℝ] Q.B →₀ ℝ) (e : Bool),
    REFLX.IsDiag Q Q d δ e →
      ∀ (ω : Q.B → Q.B →₀ ℝ),
        F74.IsFundamentalWeights Q.M ω →
          ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
            F74.IsDecoration Q.cs Q.chi k →
              Set.image ⇑(REFLX.dmap Q Q δ e) '' FANZETA.cones Q.cs Q.chi ω k = FANZETA.cones Q.cs Q.chi ω k
```

Definitions of the project: [`REFLX.IsIsoOn`](VERIFY-DEFINITIONS-3.md#def-reflx-isisoon), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`REFLX.dmap`](VERIFY-DEFINITIONS-3.md#def-reflx-dmap), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`REFLX.IsVx`](VERIFY-DEFINITIONS-3.md#def-reflx-isvx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`REFLX.IsDiag`](VERIFY-DEFINITIONS-3.md#def-reflx-isdiag), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_6_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Reflx.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 7.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-8). Status: formal proof.

Note: part (4) with the homotopy Cohen-Macaulay property and the wedges for the links: Isometries_homotopy.

<a id="thm-clusterfan-theorem-6-8"></a>
**Lean theorem** `ClusterFan.Theorem_6_8` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_6_8 : FANGAPA.T68

def FANGAPA.T68 : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
      F74.IsDecoration Q.cs Q.chi k →
        ∀ (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ),
          (∀ (x y : Q.B →₀ ℝ),
              ((F16.CoxeterMatrix.geometricForm Q.M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm Q.M) x) y) →
            (∀ (w : Q.G),
                ∃ (w' : Q.G),
                  ∀ (y : Q.B →₀ ℝ),
                    g (((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y) =
                      ((F16.CoxeterSystem.geometricRepresentation Q.cs) w') (g y)) →
              (∃! e : Bool, SGX.Typ Q g e) ∧
                ∀ (e : Bool),
                  SGX.Typ Q g e →
                    ∀ (j : ℤ),
                      j % 2 = ↑e.toNat →
                        have L := SGX.cL g (Real.pi * ↑j / (↑Q.chi.order + 2));
                        have U := (L - 1).ker;
                        (∃ (τ : Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B), FANGAPA.IsActZ Q k g j τ) ∧
                          ∀ (τ : Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B),
                            FANGAPA.IsActZ Q k g j τ →
                              (∀ (b : Bool), REFLX.IsIsoOn (F16.cpf Q.cs Q.chi) (F16.cpf Q.cs Q.chi) (τ b)) ∧
                                ((∀ c ∈ F74.Xi Q.cs Q.chi ω k,
                                      ⇑L '' F74.coneOf (F74.xiRay Q.chi k) c = F74.coneOf (F74.xiRay Q.chi k) c ↔
                                        Finset.image (FANIND.lift2 τ) c = c) ∧
                                    F74.IsCompleteFan U (F74.orbitSum (F74.xiRay Q.chi k))
                                        (F16.orbitC (F74.Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) ∧
                                      Finset.image
                                            (fun (S : Finset (F16.AtomOf (F74.XiVtx Q.B))) ↦ S.biUnion F16.AtomOf.val)
                                            (F16.orbitC (F74.Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) =
                                          {c ∈ F74.Xi Q.cs Q.chi ω k | Finset.image (FANIND.lift2 τ) c = c} ∧
                                        Module.finrank ℝ ↥U = Module.finrank ℝ ↥(↑g ∘ₗ ↑g - 1).ker) ∧
                                  ∃ (n₁ : ℕ) (n₂ : ℕ),
                                    (∀ F ∈ F1.facets (F16.orbitC (F74.Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)),
                                        SGX.cntc false F = n₁ ∧ SGX.cntc true F = n₂) ∧
                                      (F1.IsPure (F16.orbitC (F16.cpf Q.cs Q.chi) (τ false)) ∧
                                          F1.dim (F16.orbitC (F16.cpf Q.cs Q.chi) (τ false)) = ↑n₁ - 1 ∧
                                            F1.IsCM (F16.orbitC (F16.cpf Q.cs Q.chi) (τ false))) ∧
                                        (F1.IsPure (F16.orbitC (F16.cpf Q.cs Q.chi) (τ true)) ∧
                                            F1.dim (F16.orbitC (F16.cpf Q.cs Q.chi) (τ true)) = ↑n₂ - 1 ∧
                                              F1.IsCM (F16.orbitC (F16.cpf Q.cs Q.chi) (τ true))) ∧
                                          n₁ + n₂ = Module.finrank ℝ ↥U
```

Definitions of the project: [`REFLX.IsIsoOn`](VERIFY-DEFINITIONS-3.md#def-reflx-isisoon), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`SGX.cL`](VERIFY-DEFINITIONS-3.md#def-sgx-cl), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANGAPA.IsActZ`](VERIFY-DEFINITIONS-2.md#def-fangapa-isactz), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`SGX.Typ`](VERIFY-DEFINITIONS-3.md#def-sgx-typ), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`SGX.cntc`](VERIFY-DEFINITIONS-3.md#def-sgx-cntc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANIND.lift2`](VERIFY-DEFINITIONS-2.md#def-fanind-lift2).

```text
'ClusterFan.Theorem_6_8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsFundamentalWeights Q.M ω`, `F74.IsDecoration Q.cs Q.chi k`, `∀ (x y : Q.B →₀ ℝ), ((F16.CoxeterMatrix.geometricForm Q.M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm Q.M) x) y`, `∀ (w : Q.G), ∃ (w' : Q.G), ∀ (y : Q.B →₀ ℝ), g (((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y) = ((F16.CoxeterSystem.geometricRepresentation Q.cs) w') (g y)`.

The proof is in `Library/Steps/Fangapa.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-isometries-homotopy"></a>
**Lean theorem** `ClusterFan.Isometries_homotopy` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Isometries_homotopy : REFLH.T68H

def REFLH.T68H : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
      F74.IsDecoration Q.cs Q.chi k →
        ∀ (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ),
          (∀ (x y : Q.B →₀ ℝ),
              ((F16.CoxeterMatrix.geometricForm Q.M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm Q.M) x) y) →
            (∀ (w : Q.G),
                ∃ (w' : Q.G),
                  ∀ (y : Q.B →₀ ℝ),
                    g (((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y) =
                      ((F16.CoxeterSystem.geometricRepresentation Q.cs) w') (g y)) →
              (∃! e : Bool, SGX.Typ Q g e) ∧
                ∀ (e : Bool),
                  SGX.Typ Q g e →
                    ∀ (j : ℤ),
                      j % 2 = ↑e.toNat →
                        have L := SGX.cL g (Real.pi * ↑j / (↑Q.chi.order + 2));
                        have U := (L - 1).ker;
                        (∃ (τ : Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B), FANGAPA.IsActZ Q k g j τ) ∧
                          ∀ (τ : Bool → F16.CPFVtx Q.B → F16.CPFVtx Q.B),
                            FANGAPA.IsActZ Q k g j τ →
                              (∀ (b : Bool), REFLX.IsIsoOn (F16.cpf Q.cs Q.chi) (F16.cpf Q.cs Q.chi) (τ b)) ∧
                                ((∀ c ∈ F74.Xi Q.cs Q.chi ω k,
                                      ⇑L '' F74.coneOf (F74.xiRay Q.chi k) c = F74.coneOf (F74.xiRay Q.chi k) c ↔
                                        Finset.image (FANIND.lift2 τ) c = c) ∧
                                    F74.IsCompleteFan U (F74.orbitSum (F74.xiRay Q.chi k))
                                        (F16.orbitC (F74.Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) ∧
                                      Finset.image
                                            (fun (S : Finset (F16.AtomOf (F74.XiVtx Q.B))) ↦ S.biUnion F16.AtomOf.val)
                                            (F16.orbitC (F74.Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)) =
                                          {c ∈ F74.Xi Q.cs Q.chi ω k | Finset.image (FANIND.lift2 τ) c = c} ∧
                                        Module.finrank ℝ ↥U = Module.finrank ℝ ↥(↑g ∘ₗ ↑g - 1).ker) ∧
                                  ∃ (n₁ : ℕ) (n₂ : ℕ),
                                    (∀ F ∈ F1.facets (F16.orbitC (F74.Xi Q.cs Q.chi ω k) (FANIND.lift2 τ)),
                                        SGX.cntc false F = n₁ ∧ SGX.cntc true F = n₂) ∧
                                      REFLH.HCMW (F16.orbitC (F16.cpf Q.cs Q.chi) (τ false)) ↑n₁ ∧
                                        REFLH.HCMW (F16.orbitC (F16.cpf Q.cs Q.chi) (τ true)) ↑n₂ ∧
                                          n₁ + n₂ = Module.finrank ℝ ↥U
```

Definitions of the project: [`REFLX.IsIsoOn`](VERIFY-DEFINITIONS-3.md#def-reflx-isisoon), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`REFLH.HCMW`](VERIFY-DEFINITIONS.md#def-reflh-hcmw), [`SGX.cL`](VERIFY-DEFINITIONS-3.md#def-sgx-cl), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANGAPA.IsActZ`](VERIFY-DEFINITIONS-2.md#def-fangapa-isactz), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`SGX.Typ`](VERIFY-DEFINITIONS-3.md#def-sgx-typ), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`SGX.cntc`](VERIFY-DEFINITIONS-3.md#def-sgx-cntc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANIND.lift2`](VERIFY-DEFINITIONS-2.md#def-fanind-lift2).

```text
'ClusterFan.Isometries_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsFundamentalWeights Q.M ω`, `F74.IsDecoration Q.cs Q.chi k`, `∀ (x y : Q.B →₀ ℝ), ((F16.CoxeterMatrix.geometricForm Q.M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm Q.M) x) y`, `∀ (w : Q.G), ∃ (w' : Q.G), ∀ (y : Q.B →₀ ℝ), g (((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y) = ((F16.CoxeterSystem.geometricRepresentation Q.cs) w') (g y)`.

The proof is in `Library/Steps/Reflhcm.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 7.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-9). Status: formal proof.

<a id="thm-clusterfan-lemma-6-9"></a>
**Lean theorem** `ClusterFan.Lemma_6_9` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_9 : REFLX.L69

def REFLX.L69 : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
      F74.IsDecoration Q.cs Q.chi k →
        ∀ (F A A' : Finset (F74.XiVtx Q.B)),
          F ∪ A ∈ F74.Xi Q.cs Q.chi ω k →
            F ∪ A' ∈ F74.Xi Q.cs Q.chi ω k →
              (∀ v ∈ A, v.half = false) →
                (∀ v ∈ A', v.half = true) →
                  ∃ (w : Q.G),
                    (∀ v ∈ F, L90SPH.xiAct Q.cs w v = v) ∧
                      F ∪ Finset.image (L90SPH.xiAct Q.cs w) A ∪ A' ∈ F74.Xi Q.cs Q.chi ω k
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`L90SPH.xiAct`](VERIFY-DEFINITIONS-2.md#def-l90sph-xiact), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_6_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsFundamentalWeights Q.M ω`, `F74.IsDecoration Q.cs Q.chi k`, `F ∪ A ∈ F74.Xi Q.cs Q.chi ω k`, `F ∪ A' ∈ F74.Xi Q.cs Q.chi ω k`, `∀ v ∈ A, v.half = false`, `∀ v ∈ A', v.half = true`.

The proof is in `Library/Steps/Reflx.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 7.10

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-10). Status: formal proof.

Note: the homotopy Cohen-Macaulay property and the wedges for the links: Dihedral_homotopy; with the sum of the dimensions: Reflections_homotopy.

<a id="thm-clusterfan-corollary-6-10-a"></a>
**Lean theorem** `ClusterFan.Corollary_6_10_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_10_a : REFLX.MAIN2
```

This is the same proposition as in `ClusterFan.Main_Theorem_b`: [entry 1.2](VERIFY.md#entry-1-2).

```text
'ClusterFan.Corollary_6_10_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Reflx.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-10-b"></a>
**Lean theorem** `ClusterFan.Corollary_6_10_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_10_b : FANJOIN.THMC
```

This is the same proposition as in `ClusterFan.Theorem_C`: [entry 1.11](VERIFY.md#entry-1-11).

```text
'ClusterFan.Corollary_6_10_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-10-c"></a>
**Lean theorem** `ClusterFan.Corollary_6_10_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_10_c : FANDIH.UNIT_FANDIH
```

This is the same proposition as in `ClusterFan.Main_Theorem_c`: [entry 1.3](VERIFY.md#entry-1-3).

```text
'ClusterFan.Corollary_6_10_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F ∈ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi}`.

The proof is in `Library/Steps/Fandih.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Dihedral_homotopy`: [entry 1.4](VERIFY.md#entry-1-4).

- `ClusterFan.Reflections_homotopy`: [entry 1.12](VERIFY.md#entry-1-12).

## Example 7.11 (a flat)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-11). Status: formal proof.

<a id="thm-clusterfan-example-6-11-a"></a>
**Lean theorem** `ClusterFan.Example_6_11_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_6_11_a : REFLX.EX611

def REFLX.EX611 : Prop :=
((∀ (i : Fin 3), F16.simpleRoot i = SXFLAT.u3 i.castSucc - SXFLAT.u3 i.succ) ∧
    ∀ (i j : Fin 4), FANPLACE.ip (CoxeterMatrix.A 3) (SXFLAT.u3 i) (SXFLAT.u3 j) = (if i = j then 1 else 0) - 1 / 4) ∧
  ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W)
    (χ : F16.Bicolouring cs),
    have Y := R3EVEN.flat (CoxeterMatrix.A 3) {F16.simpleRoot 0};
    (χ.colour 1 = true →
        (∀ (ω : Fin 3 → Fin 3 →₀ ℝ),
            F74.IsFundamentalWeights (CoxeterMatrix.A 3) ω →
              ∀ (k : (Fin 3 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                F74.IsDecoration cs χ k →
                  ∃ (r : Fin 6 → F16.AtomOf (F74.XiVtx (Fin 3))),
                    Function.Injective r ∧
                      (∀ (i : Fin 6), F74.orbitSum (F74.xiRay χ k) (r i) = (REFLX.eB (REFLX.cyc i), 0)) ∧
                        (∀ (i : Fin 6), ∀ v ∈ (r i).val, v.half = decide ((REFLX.cyc i).card = 2)) ∧
                          F16.verts (SXFLAT.fanOn cs χ ω k 1 Y) = Finset.image r Finset.univ ∧
                            F1.facets (SXFLAT.fanOn cs χ ω k 1 Y) =
                                Finset.image (fun (i : Fin 6) ↦ {r i, r (i + 1)}) Finset.univ ∧
                              (F1.facets (SXFLAT.fanOn cs χ ω k 1 Y)).card = 6 ∧
                                ∀ (i : Fin 6), SXFLAT.firstCount {r i, r (i + 1)} = if i = 2 ∨ i = 5 then 2 else 1) ∧
          (∃ (a : F16.CPFVtx (Fin 3)) (b : F16.CPFVtx (Fin 3)) (c : F16.CPFVtx (Fin 3)) (d : F16.CPFVtx (Fin 3)),
              a.pt = REFLX.eB {2} ∧
                b.pt = REFLX.eB {0, 1, 2} ∧
                  c.pt = REFLX.eB {3} ∧
                    d.pt = REFLX.eB {0, 1, 3} ∧
                      [a, b, c, d].Nodup ∧
                        SXFLAT.KOn cs χ F16.Refl.S 1 Y =
                          {∅, {REFLX.at1 a}, {REFLX.at1 b}, {REFLX.at1 c}, {REFLX.at1 d}, {REFLX.at1 a, REFLX.at1 b},
                            {REFLX.at1 c, REFLX.at1 d}}) ∧
            ¬F1.IsCM (SXFLAT.KOn cs χ F16.Refl.S 1 Y)) ∧
      (χ.colour 1 = false →
        ∃ (a : F16.AtomOf (F16.CPFVtx (Fin 3))) (b : F16.AtomOf (F16.CPFVtx (Fin 3))) (c :
          F16.AtomOf (F16.CPFVtx (Fin 3))) (d : F16.AtomOf (F16.CPFVtx (Fin 3))),
          [a, b, c, d].Nodup ∧ SXFLAT.KOn cs χ F16.Refl.SR 1 Y = {∅, {a}, {b}, {c}, {d}, {a, b}, {c, d}})
```

Definitions of the project: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REFLX.eB`](VERIFY-DEFINITIONS-3.md#def-reflx-eb), [`REFLX.cyc`](VERIFY-DEFINITIONS-3.md#def-reflx-cyc), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`SXFLAT.fanOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-fanon), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`SXFLAT.KOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-kon), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`SXFLAT.firstCount`](VERIFY-DEFINITIONS-3.md#def-sxflat-firstcount), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`REFLX.at1`](VERIFY-DEFINITIONS-3.md#def-reflx-at1), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`SXFLAT.u3`](VERIFY-DEFINITIONS-3.md#def-sxflat-u3), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_6_11_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Reflx.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-6-11-b"></a>
**Lean theorem** `ClusterFan.Example_6_11_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_6_11_b : FANGAPA.EXFAN

def FANGAPA.EXFAN : Prop :=
(Function.Injective REFLX.cyc ∧
    ∀ (B : Finset (Fin 4)),
      B ≠ ∅ →
        B ≠ Finset.univ →
          (REFLX.eB B ∈ R3EVEN.flat (CoxeterMatrix.A 3) {F16.simpleRoot 0} ↔ ∃ (i : Fin 6), B = REFLX.cyc i)) ∧
  ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W)
    (ω : Fin 3 → Fin 3 →₀ ℝ),
    F74.IsFundamentalWeights (CoxeterMatrix.A 3) ω →
      ({K : Set ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) | ∃ (w : W) (i : Fin 3), K = FANREAL.chamberFace cs ω w {i}} =
            {K : Set ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) |
              ∃ (B : Finset (Fin 4)), B ≠ ∅ ∧ B ≠ Finset.univ ∧ K = FANGAPA.coneE {B}} ∧
          ∀ (B B' : Finset (Fin 4)), B ≠ ∅ → B ≠ Finset.univ → FANGAPA.coneE {B} = FANGAPA.coneE {B'} → B = B') ∧
        ((∀ (S : Finset (Finset (Fin 4))),
              (∀ B ∈ S, B ≠ ∅ ∧ B ≠ Finset.univ) →
                ((∃ (w : W) (J : Finset (Fin 3)), FANGAPA.coneE S = FANREAL.chamberFace cs ω w J) ↔
                  ∀ B ∈ S, ∀ B' ∈ S, B ⊆ B' ∨ B' ⊆ B)) ∧
            ∀ (w : W) (J : Finset (Fin 3)),
              ∃ (S : Finset (Finset (Fin 4))),
                (∀ B ∈ S, B ≠ ∅ ∧ B ≠ Finset.univ) ∧ FANREAL.chamberFace cs ω w J = FANGAPA.coneE S) ∧
          ∀ (χ : F16.Bicolouring cs),
            χ.colour 1 = true →
              ∀ (k : (Fin 3 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                F74.IsDecoration cs χ k →
                  ∀ (B : Finset (Fin 4)),
                    B ≠ ∅ →
                      B ≠ Finset.univ →
                        ∃ (v : F74.XiVtx (Fin 3)),
                          {v} ∈ F74.Xi cs χ ω k ∧
                            F74.xiRay χ k v = (REFLX.eB B, 0) ∧
                              F74.xiT χ 1 v = v ∧
                                (B.card = 2 → v.half = true) ∧
                                  (B.card = 1 ∨ B.card = 3 → v.half = false) ∧
                                    ∀ (v' : F74.XiVtx (Fin 3)),
                                      {v'} ∈ F74.Xi cs χ ω k →
                                        (∃ (c : ℝ), 0 < c ∧ F74.xiRay χ k v' = c • (REFLX.eB B, 0)) → v' = v
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REFLX.eB`](VERIFY-DEFINITIONS-3.md#def-reflx-eb), [`FANGAPA.coneE`](VERIFY-DEFINITIONS-2.md#def-fangapa-conee), [`REFLX.cyc`](VERIFY-DEFINITIONS-3.md#def-reflx-cyc), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANREAL.chamberFace`](VERIFY-DEFINITIONS-2.md#def-fanreal-chamberface), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F74.xiT`](VERIFY-DEFINITIONS-2.md#def-f74-xit), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_6_11_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapa.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-6-11-c"></a>
**Lean theorem** `ClusterFan.Example_6_11_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_6_11_c : FANGAPA.EXCONJ

def FANGAPA.EXCONJ : Prop :=
∀ (Q : F18.CoxFactor) (ω : Q.B → Q.B →₀ ℝ),
  F74.IsFundamentalWeights Q.M ω →
    ∀ (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))),
      F74.IsDecoration Q.cs Q.chi k →
        ((∀ F ∈ F74.Xi Q.cs Q.chi ω k, Finset.image (F74.xiT Q.chi 1) F = F → ∀ v ∈ F, F74.xiT Q.chi 1 v = v) ∧
            {K : Set ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) |
                ∃ F ∈ F74.Xi Q.cs Q.chi ω k,
                  Finset.image (F74.xiT Q.chi 1) F = F ∧ K = F74.coneOf (F74.xiRay Q.chi k) F} =
              {K : Set ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) |
                ∃ (w : Q.G) (J : Finset Q.B), K = FANREAL.chamberFace Q.cs ω w J}) ∧
          ∀ A ⊆ F19.roots Q.cs,
            FANIND.TR Q.cs Q.chi ω k
                  {g : Q.G | ∀ y ∈ R3EVEN.flat Q.M A, ((F16.CoxeterSystem.geometricRepresentation Q.cs) g) y = y}
                  {(0, true, 1)} =
                SXFLAT.fanOn Q.cs Q.chi ω k 1 (R3EVEN.flat Q.M A) ∧
              {K : Set ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) |
                  ∃ C ∈ SXFLAT.fanOn Q.cs Q.chi ω k 1 (R3EVEN.flat Q.M A),
                    K = F74.coneOf (F74.orbitSum (F74.xiRay Q.chi k)) C} =
                {K : Set ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) |
                  (∃ (w : Q.G) (J : Finset Q.B), K = FANREAL.chamberFace Q.cs ω w J) ∧
                    ∀ z ∈ K, z.1 ∈ R3EVEN.flat Q.M A}
```

Definitions of the project: [`F19.roots`](VERIFY-DEFINITIONS-2.md#def-f19-roots), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`SXFLAT.fanOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-fanon), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANREAL.chamberFace`](VERIFY-DEFINITIONS-2.md#def-fanreal-chamberface), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FANIND.TR`](VERIFY-DEFINITIONS-2.md#def-fanind-tr), [`F74.orbitSum`](VERIFY-DEFINITIONS-2.md#def-f74-orbitsum), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F74.xiT`](VERIFY-DEFINITIONS-2.md#def-f74-xit), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_6_11_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsFundamentalWeights Q.M ω`, `F74.IsDecoration Q.cs Q.chi k`.

The proof is in `Library/Steps/Fangapa.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-6-11-d"></a>
**Lean theorem** `ClusterFan.Example_6_11_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_6_11_d : SXFLAT.UNIT_SXFLAT

def SXFLAT.UNIT_SXFLAT : Prop :=
SXFLAT.WITNESS ∧ ¬SXFLAT.CMFlat F16.Refl.S ∧ ¬SXFLAT.CMFlat F16.Refl.SR ∧ ¬SXFLAT.CountFlat ∧ SXFLAT.WITNESS2
```

Definitions of the project: [`SXFLAT.WITNESS2`](VERIFY-DEFINITIONS-3.md#def-sxflat-witness2), [`SXFLAT.WITNESS`](VERIFY-DEFINITIONS-3.md#def-sxflat-witness), [`SXFLAT.CountFlat`](VERIFY-DEFINITIONS-3.md#def-sxflat-countflat), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`SXFLAT.CMFlat`](VERIFY-DEFINITIONS-3.md#def-sxflat-cmflat).

```text
'ClusterFan.Example_6_11_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Sxflat.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-6-11-e"></a>
**Lean theorem** `ClusterFan.Example_6_11_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_6_11_e : FANGAPA.MODEL

def FANGAPA.MODEL : Prop :=
(∀ (c : ℝ) (x y : Fin 3 →₀ ℝ), FANGAPA.crd (c • x + y) = c • FANGAPA.crd x + FANGAPA.crd y) ∧
  Function.Injective FANGAPA.crd ∧
    (∀ (z : Fin 4 → ℝ), (∃ (v : Fin 3 →₀ ℝ), FANGAPA.crd v = z) ↔ ∑ i : Fin 4, z i = 0) ∧
      (∀ (x y : Fin 3 →₀ ℝ), FANPLACE.ip (CoxeterMatrix.A 3) x y = ∑ i : Fin 4, FANGAPA.crd x i * FANGAPA.crd y i) ∧
        (∀ (B : Finset (Fin 4)) (i : Fin 4), FANGAPA.crd (REFLX.eB B) i = (if i ∈ B then 1 else 0) - ↑B.card / 4) ∧
          (∀ (v : Fin 3 →₀ ℝ),
              v ∈ R3EVEN.flat (CoxeterMatrix.A 3) {F16.simpleRoot 0} ↔ FANGAPA.crd v 0 = FANGAPA.crd v 1) ∧
            ∀ (W : Type) [inst : Group W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W),
              (∀ (w : W),
                  ∃ (σ : Equiv.Perm (Fin 4)),
                    ∀ (v : Fin 3 →₀ ℝ) (i : Fin 4),
                      FANGAPA.crd (((F16.CoxeterSystem.geometricRepresentation cs) w) v) (σ i) = FANGAPA.crd v i) ∧
                ∀ (σ : Equiv.Perm (Fin 4)),
                  ∃ (w : W),
                    ∀ (v : Fin 3 →₀ ℝ) (i : Fin 4),
                      FANGAPA.crd (((F16.CoxeterSystem.geometricRepresentation cs) w) v) (σ i) = FANGAPA.crd v i
```

Definitions of the project: [`REFLX.eB`](VERIFY-DEFINITIONS-3.md#def-reflx-eb), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`FANGAPA.crd`](VERIFY-DEFINITIONS-2.md#def-fangapa-crd), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

```text
'ClusterFan.Example_6_11_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapa.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 7.12

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-12). Status: formal proof.

<a id="thm-clusterfan-lemma-6-12-a"></a>
**Lean theorem** `ClusterFan.Lemma_6_12_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_12_a : PLSPH.SPHERE

def PLSPH.SPHERE : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] (E : Submodule ℝ U)
  (ρ : ι → U) (Φ : Finset (Finset ι)),
  F74.IsCompleteFan E ρ Φ → FiniteDimensional ℝ ↥E ∧ PLSPH.IsCombSphere Φ (Module.finrank ℝ ↥E)
```

Definitions of the project: [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere).

```text
'ClusterFan.Lemma_6_12_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F74.IsCompleteFan E ρ Φ`.

The proof is in `Library/Steps/Plsph.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-6-12-b"></a>
**Lean theorem** `ClusterFan.Lemma_6_12_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_6_12_b : PLSPHW.FIXED

def PLSPHW.FIXED : Prop :=
∀ (U ι Θ : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] [inst_3 : Group Θ]
  [Finite Θ] [inst_5 : MulAction Θ ι] (σ : Θ →* Module.End ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)),
  F74.IsCompleteFan ⊤ ρ Φ →
    (∀ (θ : Θ) (v : ι), {v} ∈ Φ → ρ (θ • v) = (σ θ) (ρ v)) →
      (∀ (θ : Θ), ∀ c ∈ Φ, Finset.image (fun (v : ι) ↦ θ • v) c ∈ Φ) →
        PLSPH.IsCombSphere (ROTCM.orbitS Φ (FANFIX.maps Θ ι)) (Module.finrank ℝ ↥(⨅ (θ : Θ), (σ θ - 1).ker))
```

Definitions of the project: [`FANFIX.maps`](VERIFY-DEFINITIONS-2.md#def-fanfix-maps), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

```text
'ClusterFan.Lemma_6_12_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite Θ`, `F74.IsCompleteFan ⊤ ρ Φ`, `∀ (θ : Θ) (v : ι), {v} ∈ Φ → ρ (θ • v) = (σ θ) (ρ v)`, `∀ (θ : Θ), ∀ c ∈ Φ, Finset.image (fun (v : ι) ↦ θ • v) c ∈ Φ`.

The proof is in `Library/Steps/Plsphw.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 7.13

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-7-13). Status: formal proof.

<a id="thm-clusterfan-corollary-6-13-a"></a>
**Lean theorem** `ClusterFan.Corollary_6_13_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_13_a : PLSPHW.DOUBLED

def PLSPHW.DOUBLED : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k → PLSPH.IsCombSphere (F74.Xi cs χ ω k) (2 * Fintype.card B)
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Corollary_6_13_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Plsphw.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-13-b"></a>
**Lean theorem** `ClusterFan.Corollary_6_13_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_13_b : PLSPHW.TRACEPL

def PLSPHW.TRACEPL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            ∀ (w : W),
              ∃ (π : F74.XiVtx B ≃ F74.XiVtx B),
                (∀ c ∈ F74.Xi cs χ ω k, ∀ v ∈ c, π v = F74.xiT χ w v) ∧
                  L90SPH.RowAt cs χ k w (F16.orbitC (F74.Xi cs χ ω k) ⇑π) ∧
                    PLSPH.IsCombSphere (F16.orbitC (F74.Xi cs χ ω k) ⇑π) (L90SPH.kap cs w)
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`L90SPH.RowAt`](VERIFY-DEFINITIONS-2.md#def-l90sph-rowat), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F74.xiT`](VERIFY-DEFINITIONS-2.md#def-f74-xit), [`L90SPH.kap`](VERIFY-DEFINITIONS-2.md#def-l90sph-kap), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Corollary_6_13_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Plsphw.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-13-c"></a>
**Lean theorem** `ClusterFan.Corollary_6_13_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_13_c : PLSPHW.Q85PL

def PLSPHW.Q85PL : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (w : W),
      ∃ (V : Type) (x : LinearOrder V) (Δ : Finset (Finset V)) (X : Finset V),
        PLSPH.IsCombSphere Δ (L90SPH.kap cs w) ∧
          X ⊆ F16.verts Δ ∧
            F16.SimpIso (F1.induced Δ X) (F16.Kfw cs χ F16.Refl.SR w) ∧
              F16.SimpIso (F1.induced Δ (F16.verts Δ \ X)) (F16.Kfw cs (F62.swapChi χ) F16.Refl.SR w)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F62.swapChi`](VERIFY-DEFINITIONS-2.md#def-f62-swapchi), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`L90SPH.kap`](VERIFY-DEFINITIONS-2.md#def-l90sph-kap).

```text
'ClusterFan.Corollary_6_13_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Plsphw.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-13-d"></a>
**Lean theorem** `ClusterFan.Corollary_6_13_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_13_d : PLSPHW.PRODUCT

def PLSPHW.PRODUCT : Prop :=
∀ (K : Type) [inst : Fintype K] (U ι : K → Type) [inst_1 : (k : K) → AddCommGroup (U k)]
  [inst_2 : (k : K) → _root_.Module ℝ (U k)] [inst_3 : (k : K) → LinearOrder (ι k)]
  [inst_4 : LinearOrder ((k : K) × ι k)] (E : (k : K) → Submodule ℝ (U k)) (ρ : (k : K) → ι k → U k)
  (Φ : (k : K) → Finset (Finset (ι k))),
  (∀ (k : K), F74.IsCompleteFan (E k) (ρ k) (Φ k)) →
    F74.IsCompleteFan (Submodule.pi Set.univ E) (PLSPH.joinRay ρ) (PLSPH.joinC Φ) ∧
      PLSPH.IsCombSphere (PLSPH.joinC Φ) (∑ k : K, Module.finrank ℝ ↥(E k))
```

Definitions of the project: [`PLSPH.joinRay`](VERIFY-DEFINITIONS-3.md#def-plsph-joinray), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`PLSPH.joinC`](VERIFY-DEFINITIONS-3.md#def-plsph-joinc), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere).

```text
'ClusterFan.Corollary_6_13_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `∀ (k : K), F74.IsCompleteFan (E k) (ρ k) (Φ k)`.

The proof is in `Library/Steps/Plsphw.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-6-13-e"></a>
**Lean theorem** `ClusterFan.Corollary_6_13_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_6_13_e : PLSPHW.ALLW

def PLSPHW.ALLW : Prop :=
∀ (K : Type) [inst : Fintype K] (B W : K → Type) [inst_1 : (j : K) → Fintype (B j)]
  [inst_2 : (j : K) → DecidableEq (B j)] (M : (j : K) → CoxeterMatrix (B j)) [inst_3 : (j : K) → Group (W j)]
  [inst_4 : ∀ (j : K), Finite (W j)] (cs : (j : K) → CoxeterSystem (M j) (W j)),
  (∀ (j : K), F16.IsIrreducible (M j)) →
    ∀ (χ : (j : K) → F16.Bicolouring (cs j)) (ω : (j : K) → B j → B j →₀ ℝ),
      (∀ (j : K), F74.IsFundamentalWeights (M j) (ω j)) →
        ∀ (k : (j : K) → (B j →₀ ℝ) → ZMod (2 * ((χ j).order + 2))),
          (∀ (j : K), F74.IsDecoration (cs j) (χ j) (k j)) →
            ∀ [inst_5 : LinearOrder ((j : K) × F74.XiVtx (B j))],
              F74.IsCompleteFan ⊤ (PLSPH.joinRay fun (j : K) ↦ F74.xiRay (χ j) (k j))
                  (PLSPH.joinC fun (j : K) ↦ F74.Xi (cs j) (χ j) (ω j) (k j)) ∧
                PLSPH.IsCombSphere (PLSPH.joinC fun (j : K) ↦ F74.Xi (cs j) (χ j) (ω j) (k j))
                  (2 * ∑ j : K, Fintype.card (B j))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`PLSPH.joinRay`](VERIFY-DEFINITIONS-3.md#def-plsph-joinray), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`PLSPH.joinC`](VERIFY-DEFINITIONS-3.md#def-plsph-joinc), [`PLSPH.IsCombSphere`](VERIFY-DEFINITIONS-3.md#def-plsph-iscombsphere), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Corollary_6_13_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `∀ (j : K), Finite (W j)`, `∀ (j : K), F16.IsIrreducible (M j)`, `∀ (j : K), F74.IsFundamentalWeights (M j) (ω j)`, `∀ (j : K), F74.IsDecoration (cs j) (χ j) (k j)`.

The proof is in `Library/Steps/Plsphw.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 8.1 (homology and traces)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-1). Status: formal proof.

Note: m = 1: Theorem_7_1_a and Theorem_7_1_b, and Trace_over_flat for (3) with the assumption only over the flat; m >= 2: Theorem_11_26_a, Theorem_11_26_b, Theorem_11_26_c and Theorem_11_26_d.

<a id="thm-clusterfan-theorem-7-1-a"></a>
**Lean theorem** `ClusterFan.Theorem_7_1_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_1_a : ROTHTY.ROWS
```

This is the same proposition as in `ClusterFan.Main_Theorem_d`: [entry 1.5](VERIFY.md#entry-1-5).

```text
'ClusterFan.Theorem_7_1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Rothty.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-1-b"></a>
**Lean theorem** `ClusterFan.Theorem_7_1_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_1_b : FANGAPB.THM71

def FANGAPB.THM71 : Prop :=
∀ (Q : F18.CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)),
  FANGAPB.IsFlat Q.cs Y →
    ∀ (H : Set (ℤ × Q.G)),
      (∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) p.2) Y = Y) →
        ROTHOM.HOM (FANGAPB.KH Q Y H) (Module.finrank ℂ ↥(FANGAPB.EY Q.chi Y H)) Q.chi.order ∧
          (∀ (k : ℤ) (u : Q.G),
              Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) Y = Y →
                FANGAPB.NrmZ Q H (k, u) →
                  ROTHOM.TRACE (FANGAPB.KH Q Y H) (FANGAPB.rowZ Q.chi (k, u))
                    (Module.finrank ℂ ↥(FANGAPB.EY Q.chi Y H))
                    (Module.finrank ℂ ↥(FANGAPB.EY Q.chi Y H ⊓ FANGAPB.Eig Q.chi (k, u))) Q.chi.order) ∧
            (Y = ⊤ →
              ∃ (p : ℤ × Q.G),
                FANGAPB.KH Q Y H = FANGAPB.KZ Q p ∧
                  FANGAPB.EY Q.chi Y H = FANGAPB.Eig Q.chi p ∧
                    ∀ τ ∈ F16.cpf Q.cs Q.chi,
                      (∀ q ∈ H, Finset.image (FANGAPB.rowZ Q.chi q) τ = τ) ↔
                        Finset.image (FANGAPB.rowZ Q.chi p) τ = τ)
```

Definitions of the project: [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace), [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FANGAPB.NrmZ`](VERIFY-DEFINITIONS.md#def-fangapb-nrmz), [`FANGAPB.KH`](VERIFY-DEFINITIONS-2.md#def-fangapb-kh), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANGAPB.EY`](VERIFY-DEFINITIONS-2.md#def-fangapb-ey), [`FANGAPB.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fangapb-isflat), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_1_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FANGAPB.IsFlat Q.cs Y`, `∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) p.2) Y = Y`.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-11-26-a"></a>
**Lean theorem** `ClusterFan.Theorem_11_26_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_26_a : FCJOINE.FUSSHOM

def FCJOINE.FUSSHOM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃! st : B → B, A3EASY.IsStar χ st) ∧
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              (∃ (p : (B →₀ ℝ) × ℕ → ℤ × B), ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) ∧
                ∀ (p : (B →₀ ℝ) × ℕ → ℤ × B),
                  (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) →
                    (∃! R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)), VIII11J.IsRp χ st m p R) ∧
                      ∀ (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                        VIII11J.IsRp χ st m p R →
                          ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
                            (∀ t ∈ D, cs.IsReflection t) →
                              Y = ROTCM.fixSet cs D →
                                ∀ (H : Set (ℤ × W)),
                                  (∀ q ∈ H,
                                      Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) q.2) Y = Y) →
                                    (∀ q ∈ H,
                                        ∃! θ : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)),
                                          VIII11J.IsResm χ m R Y q θ) ∧
                                      have K := VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (VIII11J.ThetaR χ m R Y H);
                                      have s := Module.finrank ℂ ↥(VIII11J.eigR χ m Y H);
                                      ROTHOM.HOM K s (m * χ.order) ∧
                                        ROTHTY.WEDGES K s (m * χ.order) ∧
                                          ∀ (k : ℤ) (u : W),
                                            Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) u) Y = Y →
                                              (∃! g : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)),
                                                  VIII11J.IsResm χ m R Y (k, u) g) ∧
                                                ∀ (g : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y))),
                                                  VIII11J.IsResm χ m R Y (k, u) g →
                                                    (∀ q ∈ H,
                                                        ∃ q' ∈ H,
                                                          ∀
                                                            (θ θ' :
                                                              Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y))),
                                                            VIII11J.IsResm χ m R Y q θ →
                                                              VIII11J.IsResm χ m R Y q' θ' → θ * g = g * θ') →
                                                      ∀ (T : FUSS.FussVtx B → FUSS.FussVtx B),
                                                        (∀ (v : VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)),
                                                            T ↑v = ↑(g v)) →
                                                          ROTHOM.TRACE K T s
                                                            (Module.finrank ℂ
                                                              ↥(VIII11J.eigR χ m Y H ⊓
                                                                  FCJOINE.kerC cs u (FCJOINE.muM χ m k)))
                                                            (m * χ.order)
```

Definitions of the project: [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`VIII11J.eigR`](VERIFY-DEFINITIONS-3.md#def-viii11j-eigr), [`VIII11J.IsRp`](VERIFY-DEFINITIONS-3.md#def-viii11j-isrp), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`ROTHTY.WEDGES`](VERIFY-DEFINITIONS.md#def-rothty-wedges), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`VIII11J.IsResm`](VERIFY-DEFINITIONS-3.md#def-viii11j-isresm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FCJOINE.muM`](VERIFY-DEFINITIONS-2.md#def-fcjoine-mum), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`VIII11J.ThetaR`](VERIFY-DEFINITIONS-3.md#def-viii11j-thetar), [`VIII11M.PlOf`](VERIFY-DEFINITIONS-3.md#def-viii11m-plof), [`FCJOINE.kerC`](VERIFY-DEFINITIONS-2.md#def-fcjoine-kerc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_11_26_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-11-26-b"></a>
**Lean theorem** `ClusterFan.Theorem_11_26_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_26_b : ROTLEV.SETS

def ROTLEV.SETS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m → ∀ (D : Set W) (H : Set (ℕ × W)), ROTLEV.CLAIMS cs χ m (FUSSRAY.cpfmOn cs χ m (ROTCM.fixSet cs D)) D H
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`ROTLEV.CLAIMS`](VERIFY-DEFINITIONS-3.md#def-rotlev-claims), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

```text
'ClusterFan.Theorem_11_26_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Rotlev.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-11-26-c"></a>
**Lean theorem** `ClusterFan.Theorem_11_26_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_26_c : FUSSLEM.MAPS

def FUSSLEM.MAPS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ((∀ (p : ℤ × W) (z : ROTHOM.VC B),
              (FUSSLEM.AP cs χ m p) z = z ↔
                (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2)) z =
                  Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑p.1) / (↑m * ↑χ.order + 2)) • z) ∧
            (∀ (p q : ℤ × W), FUSSLEM.AP cs χ m (p.1 + q.1, p.2 * q.2) = FUSSLEM.AP cs χ m p ∘ₗ FUSSLEM.AP cs χ m q) ∧
              FUSSLEM.AP cs χ m (0, 1) = LinearMap.id ∧
                ∀ (j k : ℤ) (w : W), FUSSLEM.AP cs χ m (j + k * FUSSLEM.LL χ m, w) = FUSSLEM.AP cs χ m (j, w)) ∧
          ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
            (FUSSLEM.thP χ m (1, 1) (R3EVEN.fuR χ m v) = v ∧ R3EVEN.fuR χ m (FUSSLEM.thP χ m (1, 1) v) = v) ∧
              (∀ (p q : ℤ × W),
                  FUSSLEM.thP χ m q v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                    FUSSLEM.thP χ m (p.1 + q.1, p.2 * q.2) v = FUSSLEM.thP χ m p (FUSSLEM.thP χ m q v)) ∧
                (∀ (w : W), FUSSLEM.thP χ m (0, w) v = R3EVEN.fuAct cs w v) ∧
                  (∀ (j k : ℤ) (w : W), FUSSLEM.thP χ m (j + k * FUSSLEM.LL χ m, w) v = FUSSLEM.thP χ m (j, w) v) ∧
                    ∀ (p : ℤ × W), FUSSLEM.rho1 χ m (FUSSLEM.thP χ m p v) = (FUSSLEM.AP cs χ m p) (FUSSLEM.rho1 χ m v)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSLEM.rho1`](VERIFY-DEFINITIONS-2.md#def-fusslem-rho1), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.thP`](VERIFY-DEFINITIONS-2.md#def-fusslem-thp), [`FUSSLEM.LL`](VERIFY-DEFINITIONS-2.md#def-fusslem-ll), [`FUSSLEM.AP`](VERIFY-DEFINITIONS-2.md#def-fusslem-ap), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_11_26_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fusslem.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-11-26-d"></a>
**Lean theorem** `ClusterFan.Theorem_11_26_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_26_d : ROTHTY.UNIT_ROTHTY
```

This is the same proposition as in `ClusterFan.Lemma_6_6_c`: [statement](#thm-clusterfan-lemma-6-6-c).

```text
'ClusterFan.Theorem_11_26_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rothty.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-trace-over-flat"></a>
**Lean theorem** `ClusterFan.Trace_over_flat` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Trace_over_flat : FANMTR.TRACEY

def FANMTR.TRACEY : Prop :=
∀ (Q : F18.CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)),
  FANGAPB.IsFlat Q.cs Y →
    ∀ (H : Set (ℤ × Q.G)),
      (∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) p.2) Y = Y) →
        ∀ (k : ℤ) (u : Q.G),
          Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) Y = Y →
            FANMTR.NrmY Q Y H (k, u) →
              ROTHOM.TRACE (FANGAPB.KH Q Y H) (FANGAPB.rowZ Q.chi (k, u)) (Module.finrank ℂ ↥(FANGAPB.EY Q.chi Y H))
                (Module.finrank ℂ ↥(FANGAPB.EY Q.chi Y H ⊓ FANGAPB.Eig Q.chi (k, u))) Q.chi.order
```

Definitions of the project: [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace), [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANGAPB.KH`](VERIFY-DEFINITIONS-2.md#def-fangapb-kh), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`FANGAPB.EY`](VERIFY-DEFINITIONS-2.md#def-fangapb-ey), [`FANMTR.NrmY`](VERIFY-DEFINITIONS-2.md#def-fanmtr-nrmy), [`FANGAPB.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fangapb-isflat), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Trace_over_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FANGAPB.IsFlat Q.cs Y`, `∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) p.2) Y = Y`, `Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) Y = Y`, `FANMTR.NrmY Q Y H (k, u)`.

The proof is in `Library/Steps/Fanmtr.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 8.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-2). Status: formal proof.

Note: the homotopy Cohen-Macaulay property and the wedges for the links: Dihedral_homotopy.

<a id="thm-clusterfan-corollary-7-2-a"></a>
**Lean theorem** `ClusterFan.Corollary_7_2_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_7_2_a : FANDIH.UNIT_FANDIH
```

This is the same proposition as in `ClusterFan.Main_Theorem_c`: [entry 1.3](VERIFY.md#entry-1-3).

```text
'ClusterFan.Corollary_7_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F ∈ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi}`.

The proof is in `Library/Steps/Fandih.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-7-2-b"></a>
**Lean theorem** `ClusterFan.Corollary_7_2_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_7_2_b : FANELEM.ORBIT

def FANELEM.ORBIT : Prop :=
(∀ (ι Θ : Type) [inst : DecidableEq ι] [inst_1 : Group Θ] [inst_2 : MulAction Θ ι] (Φ : Finset (Finset ι)),
    (∅ ∈ Φ ∧ ∀ c ∈ Φ, ∀ d ⊆ c, d ∈ Φ) →
      (∀ (θ : Θ), ∀ c ∈ Φ, Finset.image (fun (v : ι) ↦ θ • v) c ∈ Φ) →
        ∃ (f : FANELEM.OrbFace Θ Φ ≃o FANELEM.InvFace Θ Φ), ∀ (A : FANELEM.OrbFace Θ Φ), ↑(f A) = (↑A).biUnion id) ∧
  ∀ (ι Θ : Type) [inst : LinearOrder ι] [inst_1 : Group Θ] [inst_2 : MulAction Θ ι] (Φ : Finset (Finset ι)),
    F1.IsComplex Φ →
      (∀ (θ : Θ), ∀ c ∈ Φ, Finset.image (fun (v : ι) ↦ θ • v) c ∈ Φ) →
        ∀ (S : Finset (F16.AtomOf ι)),
          S ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι) ↔ (∀ O ∈ S, FANELEM.IsAtom Θ Φ O.val) ∧ S.biUnion F16.AtomOf.val ∈ Φ
```

Definitions of the project: [`FANFIX.maps`](VERIFY-DEFINITIONS-2.md#def-fanfix-maps), [`FANELEM.IsAtom`](VERIFY-DEFINITIONS-2.md#def-fanelem-isatom), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FANELEM.InvFace`](VERIFY-DEFINITIONS-2.md#def-fanelem-invface), [`FANELEM.OrbFace`](VERIFY-DEFINITIONS-2.md#def-fanelem-orbface), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

```text
'ClusterFan.Corollary_7_2_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fanelem.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Dihedral_homotopy`: [entry 1.4](VERIFY.md#entry-1-4).

## Corollary 8.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-3). Status: formal proof.

Note: part (3), for even m, with the homotopy Cohen-Macaulay property and the wedges for the links: Even_levels_homotopy. For odd m >= 3 neither the corollary nor Lean claims this for the reflections.

<a id="thm-clusterfan-corollary-11-2-a"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_a : VIII11J.UNIT_VIII11J
```

This is the same proposition as in `ClusterFan.Definition_11_5_c`: [statement](#thm-clusterfan-definition-11-5-c).

```text
'ClusterFan.Corollary_11_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Viii11j.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-11-2-b"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_b : FCJOINC.ROTFUSS

def FCJOINC.ROTFUSS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃! st : B → B, A3EASY.IsStar χ st) ∧
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              (∃ (p : (B →₀ ℝ) × ℕ → ℤ × B), ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) ∧
                ∀ (p : (B →₀ ℝ) × ℕ → ℤ × B),
                  (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) →
                    (∃! R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)), VIII11J.IsRp χ st m p R) ∧
                      ∀ (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                        VIII11J.IsRp χ st m p R →
                          ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
                            (∀ t ∈ D, cs.IsReflection t) →
                              Y = ROTCM.fixSet cs D →
                                ∀ (H : Set (ℤ × W)),
                                  (∀ q ∈ H,
                                      Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) q.2) Y = Y) →
                                    (∀ q ∈ H,
                                        ∃! θ : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)),
                                          VIII11J.IsResm χ m R Y q θ) ∧
                                      (∀ θ ∈ VIII11J.ThetaR χ m R Y H, VIII1STEP.IsAutP (FUSSRAY.cpfmOn cs χ m Y) θ) ∧
                                        have K := VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (VIII11J.ThetaR χ m R Y H);
                                        have s := Module.finrank ℂ ↥(VIII11J.eigR χ m Y H);
                                        F1.IsPure K ∧
                                          F1.dim K = ↑s - 1 ∧
                                            REM8.IsHCM K ∧
                                              F1.IsCM K ∧ ∀ (i : ℤ), i ≠ ↑s - 1 → Subsingleton (F1.homology K i)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`VIII11J.eigR`](VERIFY-DEFINITIONS-3.md#def-viii11j-eigr), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`VIII11J.IsRp`](VERIFY-DEFINITIONS-3.md#def-viii11j-isrp), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`REM8.IsHCM`](VERIFY-DEFINITIONS.md#def-rem8-ishcm), [`VIII11J.IsResm`](VERIFY-DEFINITIONS-3.md#def-viii11j-isresm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`VIII11J.ThetaR`](VERIFY-DEFINITIONS-3.md#def-viii11j-thetar), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp), [`VIII11M.PlOf`](VERIFY-DEFINITIONS-3.md#def-viii11m-plof).

```text
'ClusterFan.Corollary_11_2_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Fcjoinc.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-11-2-c"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_c : FCJOINC.DUALFUSS

def FCJOINC.DUALFUSS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (st : B → B),
          A3EASY.IsStar χ st →
            ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
              (∀ t ∈ D, cs.IsReflection t) →
                Y = ROTCM.fixSet cs D →
                  ∀ (w : W),
                    Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) Y = Y →
                      (∃! K : Finset (Finset (A3EASY.Vt B)), FLEVM.IsCPFY χ st m Y K) ∧
                        ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                          FLEVM.IsCPFY χ st m Y K →
                            (∃! θ : Equiv.Perm (VIII1STEP.VS K),
                                FCJOINC.Ind K (fun (v : A3EASY.Vt B) ↦ VIII11M.S1 (VIII11M.Wa cs w v)) θ) ∧
                              (∃! θ : Equiv.Perm (VIII1STEP.VS K),
                                  FCJOINC.Ind K (fun (v : A3EASY.Vt B) ↦ VIII11M.S2 χ st (VIII11M.Wa cs w v)) θ) ∧
                                ∀ (θ₁ θ₂ : Equiv.Perm (VIII1STEP.VS K)),
                                  FCJOINC.Ind K (fun (v : A3EASY.Vt B) ↦ VIII11M.S1 (VIII11M.Wa cs w v)) θ₁ →
                                    FCJOINC.Ind K (fun (v : A3EASY.Vt B) ↦ VIII11M.S2 χ st (VIII11M.Wa cs w v)) θ₂ →
                                      VIII1STEP.IsAutP K θ₁ ∧
                                        VIII1STEP.IsAutP K θ₂ ∧
                                          have d :=
                                            Module.finrank ℝ
                                              ↥(Y ⊓
                                                  ((F16.CoxeterSystem.geometricRepresentation cs) w *
                                                        (F16.CoxeterSystem.geometricRepresentation cs) w -
                                                      1).ker);
                                          ∀ (i : ℤ),
                                            Nonempty
                                              (F1.homology (FCJOINC.Orb1 K θ₁) i ≃ₗ[ℤ]
                                                F1.cohomology (FCJOINC.Orb1 K θ₂) (↑d - 2 - i))
```

Definitions of the project: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`FCJOINC.Ind`](VERIFY-DEFINITIONS-2.md#def-fcjoinc-ind), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp), [`FCJOINC.Orb1`](VERIFY-DEFINITIONS-2.md#def-fcjoinc-orb1), [`FLEVM.IsCPFY`](VERIFY-DEFINITIONS-2.md#def-flevm-iscpfy), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Corollary_11_2_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `A3EASY.IsStar χ st`, `∀ t ∈ D, cs.IsReflection t`, `Y = ROTCM.fixSet cs D`, `Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) Y = Y`.

The proof is in `Library/Steps/Fcjoinc.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-11-2-d"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_d : FLEVM.COR3

def FLEVM.COR3 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        Even m →
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              ∀ A ⊆ F16.roots cs,
                ∀ (w : W),
                  Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) (R3EVEN.flat M A) =
                      R3EVEN.flat M A →
                    ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                      FLEVM.IsCPFY χ st m (R3EVEN.flat M A) K →
                        have K₁ := F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S1 (VIII11M.Wa cs w v);
                        have K₂ := F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S2 χ st (VIII11M.Wa cs w v);
                        (F1.IsPure K₁ ∧
                            F1.IsCM K₁ ∧
                              F1.dim K₁ = ↑(Module.finrank ℝ ↥(R3EVEN.flat M A ⊓ A3EASY.fixP cs w)) - 1 ∧
                                SHL.Shellable K₁) ∧
                          F1.IsPure K₂ ∧
                            F1.IsCM K₂ ∧
                              F1.dim K₂ = ↑(Module.finrank ℝ ↥(R3EVEN.flat M A ⊓ A3EASY.fixN cs w)) - 1 ∧
                                SHL.Shellable K₂
```

Definitions of the project: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`A3EASY.fixN`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixn), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`A3EASY.fixP`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixp), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`FLEVM.IsCPFY`](VERIFY-DEFINITIONS-2.md#def-flevm-iscpfy).

```text
'ClusterFan.Corollary_11_2_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `Even m`, `A3EASY.IsStar χ st`, `A ⊆ F16.roots cs`, `Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) (R3EVEN.flat M A) = R3EVEN.flat M A`, `FLEVM.IsCPFY χ st m (R3EVEN.flat M A) K`.

The proof is in `Library/Steps/Flevm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-11-2-e"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_e : FUSSFAN.REFL

def FUSSFAN.REFL : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (D : Set W) (w : W),
          have Y := ROTCM.fixSet cs D;
          have g := (F16.CoxeterSystem.geometricRepresentation cs) w;
          have d := Module.finrank ℝ ↥(Y ⊓ (g - 1).ker) + Module.finrank ℝ ↥(Y ⊓ (g + 1).ker);
          (∀ (i : ℤ),
              Nonempty
                (F1.homology
                    (ROTCM.orbitS (FUSSRAY.cpfmOn cs χ m Y)
                      {fun (v : FUSS.FussVtx B) ↦ FUSSRED.S12 χ m false (R3EVEN.fuAct cs w v)})
                    i ≃ₗ[ℤ]
                  F1.cohomology
                    (ROTCM.orbitS (FUSSRAY.cpfmOn cs χ m Y)
                      {fun (v : FUSS.FussVtx B) ↦ FUSSRED.S12 χ m true (R3EVEN.fuAct cs w v)})
                    (↑d - 2 - i))) ∧
            ((∀ y ∈ Y, g y ∈ Y) → d = Module.finrank ℝ ↥(Y ⊓ (g * g - 1).ker))
```

Definitions of the project: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`FUSSRED.S12`](VERIFY-DEFINITIONS.md#def-fussred-s12), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Corollary_11_2_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Fussfan.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-11-2-f"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_f : ROTHTY.UNIT_ROTHTY
```

This is the same proposition as in `ClusterFan.Lemma_6_6_c`: [statement](#thm-clusterfan-lemma-6-6-c).

```text
'ClusterFan.Corollary_11_2_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rothty.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-11-2-g"></a>
**Lean theorem** `ClusterFan.Corollary_11_2_g` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_11_2_g : A3EASY.UNIT_A3EASY

def A3EASY.UNIT_A3EASY : Prop :=
A3EASY.MODEL ∧ A3EASY.CONJ ∧ A3EASY.THMD2 ∧ A3EASY.REFL57 ∧ A3EASY.ROT1838 ∧ A3EASY.ROT1375
```

Definitions of the project: [`A3EASY.CONJ`](VERIFY-DEFINITIONS-2.md#def-a3easy-conj), [`A3EASY.ROT1838`](VERIFY-DEFINITIONS-2.md#def-a3easy-rot1838), [`A3EASY.MODEL`](VERIFY-DEFINITIONS-2.md#def-a3easy-model), [`A3EASY.ROT1375`](VERIFY-DEFINITIONS-2.md#def-a3easy-rot1375), [`A3EASY.THMD2`](VERIFY-DEFINITIONS-2.md#def-a3easy-thmd2), [`A3EASY.REFL57`](VERIFY-DEFINITIONS-2.md#def-a3easy-refl57).

```text
'ClusterFan.Corollary_11_2_g' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/A3easy.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-even-levels-homotopy"></a>
**Lean theorem** `ClusterFan.Even_levels_homotopy` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Even_levels_homotopy : REFLH.EVENH

def REFLH.EVENH : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        Even m →
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              (∀ A ⊆ F16.roots cs,
                  ∀ (w : W),
                    Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) (R3EVEN.flat M A) =
                        R3EVEN.flat M A →
                      ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                        FLEVM.IsCPFY χ st m (R3EVEN.flat M A) K →
                          REFLH.HCMW (F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S1 (VIII11M.Wa cs w v))
                              ↑(Module.finrank ℝ ↥(R3EVEN.flat M A ⊓ A3EASY.fixP cs w)) ∧
                            REFLH.HCMW (F16.orbitC K fun (v : A3EASY.Vt B) ↦ VIII11M.S2 χ st (VIII11M.Wa cs w v))
                              ↑(Module.finrank ℝ ↥(R3EVEN.flat M A ⊓ A3EASY.fixN cs w))) ∧
                ∀ [inst_4 : LinearOrder (A3EASY.Vt B)] (K : Finset (Finset (A3EASY.Vt B))),
                  A3EASY.IsCPF χ st m K →
                    ∀ (n : ℕ) (w : W),
                      REFLH.HCMW
                        (F16.orbitC K fun (v : A3EASY.Vt B) ↦ (VIII11M.Rm χ st)^[n] (VIII11M.S1 (VIII11M.Wa cs w v)))
                        (F1.dim
                            (F16.orbitC K fun (v : A3EASY.Vt B) ↦
                              (VIII11M.Rm χ st)^[n] (VIII11M.S1 (VIII11M.Wa cs w v))) +
                          1)
```

Definitions of the project: [`A3EASY.Vt`](VERIFY-DEFINITIONS-2.md#def-a3easy-vt), [`REFLH.HCMW`](VERIFY-DEFINITIONS.md#def-reflh-hcmw), [`A3EASY.fixN`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixn), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`A3EASY.fixP`](VERIFY-DEFINITIONS-2.md#def-a3easy-fixp), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`A3EASY.IsCPF`](VERIFY-DEFINITIONS-2.md#def-a3easy-iscpf), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`FLEVM.IsCPFY`](VERIFY-DEFINITIONS-2.md#def-flevm-iscpfy).

```text
'ClusterFan.Even_levels_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `Even m`, `A3EASY.IsStar χ st`.

The proof is in `Library/Steps/Reflhcm.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-4). Status: formal proof.

Note: m = 1, each flat Y, on the complex CPF(W) itself: One_rotation; its second part is the last sentence, for Y = V. Lemma_11_29 is for all m >= 1 and each flat, in the coordinates of CPF^(m)(W). Lemma_7_4 is the case m = 1 and Y = V.

<a id="thm-clusterfan-one-rotation"></a>
**Lean theorem** `ClusterFan.One_rotation` (import `ClusterFan.Statements`). New in `cluster-fan-v1.2`.

The first part is the lemma for each flat `Y` and each set `H` of pairs; the second part is the last sentence, for `Y = V`.

```lean
theorem ClusterFan.One_rotation : ONEMAPONE.LEM84

def ONEMAPONE.LEM84 : Prop :=
(∀ (Q : F18.CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)),
    FANGAPB.IsFlat Q.cs Y →
      ∀ (H : Set (ℤ × Q.G)),
        (∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation Q.cs) p.2) Y = Y) →
          ∃ (q : ℤ × Q.G),
            (∀ (z : ROTHOM.VC Q.B),
                z ∈ (FANGAPB.thZ Q.chi q - 1).ker ↔
                  z ∈ Submodule.baseChange ℂ Y ∧ ∀ p ∈ H, (FANGAPB.thZ Q.chi p) z = z) ∧
              (∀ τ ∈ F16.cpf Q.cs Q.chi,
                  Finset.image (FANGAPB.rowZ Q.chi q) τ = τ ↔
                    τ ∈ ROTCM.cpfOn Q.cs Q.chi Y ∧ ∀ T ∈ FANGAPB.Th Q.chi H, Finset.image T τ = τ) ∧
                FANGAPB.KH Q Y H = FANGAPB.KZ Q q) ∧
  ∀ (Q : F18.CoxFactor) (H : Set (ℤ × Q.G)),
    ∃ (q : ℤ × Q.G),
      (∀ (z : ROTHOM.VC Q.B), z ∈ (FANGAPB.thZ Q.chi q - 1).ker ↔ ∀ p ∈ H, (FANGAPB.thZ Q.chi p) z = z) ∧
        (∀ τ ∈ F16.cpf Q.cs Q.chi,
            (∀ p ∈ H, Finset.image (FANGAPB.rowZ Q.chi p) τ = τ) ↔ Finset.image (FANGAPB.rowZ Q.chi q) τ = τ) ∧
          ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H) = FANGAPB.KZ Q q
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`FANGAPB.thZ`](VERIFY-DEFINITIONS-2.md#def-fangapb-thz), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FANGAPB.KH`](VERIFY-DEFINITIONS-2.md#def-fangapb-kh), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`FANGAPB.IsFlat`](VERIFY-DEFINITIONS-2.md#def-fangapb-isflat), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`FANGAPB.Th`](VERIFY-DEFINITIONS.md#def-fangapb-th).

```text
'ClusterFan.One_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Onemapone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-7-4"></a>
**Lean theorem** `ClusterFan.Lemma_7_4` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_7_4 : FANGAPB.THMD
```

This is the same proposition as in `ClusterFan.Theorem_D_a`: [entry 1.13](VERIFY.md#entry-1-13).

```text
'ClusterFan.Lemma_7_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-11-29"></a>
**Lean theorem** `ClusterFan.Lemma_11_29` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_29 : FUSSLEM.L1129

def FUSSLEM.L1129 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (D : Set W) (H : Set (ℤ × W)),
          ∃ (q : ℤ × W),
            (FUSSLEM.AP cs χ m q - 1).ker = FUSSLEM.EP cs χ m (ROTCM.fixSet cs D) H ∧
              (∀ τ ∈ P1OF.cpfL cs χ m,
                  Finset.image (FUSSLEM.thP χ m q) τ = τ ↔
                    τ ∈ FUSSRAY.cpfmOn cs χ m (ROTCM.fixSet cs D) ∧ ∀ p ∈ H, Finset.image (FUSSLEM.thP χ m p) τ = τ) ∧
                ROTCM.orbitS (FUSSRAY.cpfmOn cs χ m (ROTCM.fixSet cs D)) (FUSSLEM.thP χ m '' H) =
                  ROTCM.orbitS (P1OF.cpfL cs χ m) {FUSSLEM.thP χ m q}
```

Definitions of the project: [`FUSSLEM.EP`](VERIFY-DEFINITIONS-2.md#def-fusslem-ep), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.thP`](VERIFY-DEFINITIONS-2.md#def-fusslem-thp), [`FUSSLEM.AP`](VERIFY-DEFINITIONS-2.md#def-fusslem-ap), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits).

```text
'ClusterFan.Lemma_11_29' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fusslem.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-5). Status: formal proof.

<a id="thm-clusterfan-lemma-7-5-a"></a>
**Lean theorem** `ClusterFan.Lemma_7_5_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_7_5_a : P6L25.UNIT_P6L25

def P6L25.UNIT_P6L25 : Prop :=
P6L25.GeneralTrace ∧ P6L25.ParkingTrace
```

Definitions of the project: [`P6L25.ParkingTrace`](VERIFY-DEFINITIONS-3.md#def-p6l25-parkingtrace).

```text
'ClusterFan.Lemma_7_5_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/P6l25.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-lemma-7-5-b"></a>
**Lean theorem** `ClusterFan.Lemma_7_5_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_7_5_b : P6L25.GeneralTrace

def P6L25.GeneralTrace : Prop :=
∀ (V : Type) [inst : Fintype V] [inst_1 : LinearOrder V] (Y : Finset (Finset V)) (g : Equiv.Perm V),
  LCTRO.IsCx Y →
    (∀ s ∈ Y, Finset.map (Equiv.toEmbedding g) s ∈ Y) →
      (∃ (φ : (k : ℕ) → LCTRO.H V Y k →ₗ[ℚ] LCTRO.H V Y k),
          ∀ (k : ℕ) (z z' : ↥(LCTRO.Z V Y k)),
            ↑z' = (LCTRO.gC Y g k) ↑z → (φ k) (LCTRO.hcls V Y k z) = LCTRO.hcls V Y k z') ∧
        ∀ (φ : (k : ℕ) → LCTRO.H V Y k →ₗ[ℚ] LCTRO.H V Y k),
          (∀ (k : ℕ) (z z' : ↥(LCTRO.Z V Y k)),
              ↑z' = (LCTRO.gC Y g k) ↑z → (φ k) (LCTRO.hcls V Y k z) = LCTRO.hcls V Y k z') →
            ∑ k ∈ Finset.range (Fintype.card V + 1), (-1) ^ (k + 1) * (LinearMap.trace ℚ (LCTRO.H V Y k)) (φ k) =
              LCTRO.rchiK Y g
```

Definitions of the project: [`LCTRO.rchiK`](VERIFY-DEFINITIONS-3.md#def-lctro-rchik), [`LCTRO.gC`](VERIFY-DEFINITIONS.md#def-lctro-gc), [`LCTRO.hcls`](VERIFY-DEFINITIONS.md#def-lctro-hcls), [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`LCTRO.IsCx`](VERIFY-DEFINITIONS-3.md#def-lctro-iscx).

```text
'ClusterFan.Lemma_7_5_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `LCTRO.IsCx Y`, `∀ s ∈ Y, Finset.map (Equiv.toEmbedding g) s ∈ Y`.

The proof is in `Library/Steps/P6l25.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 8.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-6). Status: formal proof.

<a id="thm-clusterfan-theorem-7-6-a"></a>
**Lean theorem** `ClusterFan.Theorem_7_6_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_6_a : VI1STEP.ROTATIONS

def VI1STEP.ROTATIONS : Prop :=
∀ (Q : F18.CoxFactor),
  (∃ (R : Equiv.Perm (LTJ.Vt Q)), ∀ (v : LTJ.Vt Q), ↑(R v) = F16.Rx Q.chi ↑v) ∧
    (∀ (w : Q.G), ∃ (a : Equiv.Perm (LTJ.Vt Q)), ∀ (v : LTJ.Vt Q), ↑(a v) = F16.act Q.cs w ↑v) ∧
      ∀ (R : Equiv.Perm (LTJ.Vt Q)),
        (∀ (v : LTJ.Vt Q), ↑(R v) = F16.Rx Q.chi ↑v) →
          ∀ (k : ℤ),
            orderOf (R ^ k) = (Q.chi.order + 2) / (↑Q.chi.order + 2).gcd k ∧
              ∀ (w : Q.G) (a : Equiv.Perm (LTJ.Vt Q)),
                (∀ (v : LTJ.Vt Q), ↑(a v) = F16.act Q.cs w ↑v) →
                  ∀ (μ : ℂ),
                    orderOf μ = (Q.chi.order + 2) / (↑Q.chi.order + 2).gcd k →
                      (∃ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
                          LTJ.Induced Q (a * R ^ k) φ) ∧
                        ∀ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
                          LTJ.Induced Q (a * R ^ k) φ →
                            (LinearMap.trace ℚ (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (Fintype.card Q.B)))
                                (φ (Fintype.card Q.B)) =
                              (-1) ^ Fintype.card Q.B *
                                (-↑Q.chi.order - 1) ^
                                  Module.finrank ℂ
                                    ↥(LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) -
                                          μ • LinearMap.id).ker
```

Definitions of the project: [`LTJ.Xc`](VERIFY-DEFINITIONS-3.md#def-ltj-xc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`LTJ.Vt`](VERIFY-DEFINITIONS-3.md#def-ltj-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`LTJ.Induced`](VERIFY-DEFINITIONS-3.md#def-ltj-induced), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_6_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Vi1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-6-b"></a>
**Lean theorem** `ClusterFan.Theorem_7_6_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_6_b (Q : F18.CoxFactor) (k : ℕ) (w : Q.G) (μ : ℂ) :
  orderOf μ = (Q.chi.order + 2) / (Q.chi.order + 2).gcd k →
    (∃ (g : Equiv.Perm (LTJ.Vt Q)), ∀ (v : LTJ.Vt Q), ↑(g v) = (F16.Rx Q.chi)^[k] (F16.act Q.cs w ↑v)) ∧
      ∀ (g : Equiv.Perm (LTJ.Vt Q)),
        (∀ (v : LTJ.Vt Q), ↑(g v) = (F16.Rx Q.chi)^[k] (F16.act Q.cs w ↑v)) →
          (∃ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
              LTJ.Induced Q g φ) ∧
            ∀ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
              LTJ.Induced Q g φ →
                (LinearMap.trace ℚ (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (Fintype.card Q.B))) (φ (Fintype.card Q.B)) =
                  (-1) ^ Fintype.card Q.B * (-↑Q.chi.order - 1) ^ RT.eigD Q.cs w μ
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`LTJ.Vt`](VERIFY-DEFINITIONS-3.md#def-ltj-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`LTJ.Xc`](VERIFY-DEFINITIONS-3.md#def-ltj-xc), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`LTJ.Induced`](VERIFY-DEFINITIONS-3.md#def-ltj-induced), [`RT.eigD`](VERIFY-DEFINITIONS-2.md#def-rt-eigd).

```text
'ClusterFan.Theorem_7_6_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `orderOf μ = (Q.chi.order + 2) / (Q.chi.order + 2).gcd k`.

The proof is in `Library/Steps/Conj86full.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 8.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-7). Status: formal proof.

Note: m = 1: Theorem_7_14_a and Theorem_7_14_b; m >= 2: Twisted_rotations_m and Twisted_trace_m.

<a id="thm-clusterfan-theorem-7-14-a"></a>
**Lean theorem** `ClusterFan.Theorem_7_14_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_14_a : TWROT.EXTROWS

def TWROT.EXTROWS : Prop :=
∀ (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B),
  F18.IsColDiag Q δ →
    ∀ (k : ℕ) (w : Q.G),
      ROTHOM.HOM (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ ROTCM.rowT Q.chi (k, w) (F18.dact δ v))
        (TWROT.mult Q δ k w) Q.chi.order
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.IsColDiag`](VERIFY-DEFINITIONS-2.md#def-f18-iscoldiag), [`F18.dact`](VERIFY-DEFINITIONS-2.md#def-f18-dact), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`TWROT.mult`](VERIFY-DEFINITIONS-3.md#def-twrot-mult), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_14_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F18.IsColDiag Q δ`.

The proof is in `Library/Steps/Twrot.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-14-b"></a>
**Lean theorem** `ClusterFan.Theorem_7_14_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_14_b : TWROT.EXTTRACE

def TWROT.EXTTRACE : Prop :=
∀ (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B),
  F18.IsColDiag Q δ →
    ∀ (k : ℕ) (w : Q.G),
      (∃ (g : Equiv.Perm (LTJ.Vt Q)), ∀ (v : LTJ.Vt Q), ↑(g v) = ROTCM.rowT Q.chi (k, w) (F18.dact δ ↑v)) ∧
        ∀ (g : Equiv.Perm (LTJ.Vt Q)),
          (∀ (v : LTJ.Vt Q), ↑(g v) = ROTCM.rowT Q.chi (k, w) (F18.dact δ ↑v)) →
            (∃ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
                LTJ.Induced Q g φ) ∧
              ∀ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
                LTJ.Induced Q g φ →
                  (LinearMap.trace ℚ (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (Fintype.card Q.B))) (φ (Fintype.card Q.B)) =
                    (-1) ^ Fintype.card Q.B * (-↑Q.chi.order - 1) ^ TWROT.mult Q δ k w
```

Definitions of the project: [`LTJ.Xc`](VERIFY-DEFINITIONS-3.md#def-ltj-xc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.IsColDiag`](VERIFY-DEFINITIONS-2.md#def-f18-iscoldiag), [`F18.dact`](VERIFY-DEFINITIONS-2.md#def-f18-dact), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`LTJ.Vt`](VERIFY-DEFINITIONS-3.md#def-ltj-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`LTJ.Induced`](VERIFY-DEFINITIONS-3.md#def-ltj-induced), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`TWROT.mult`](VERIFY-DEFINITIONS-3.md#def-twrot-mult), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_14_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F18.IsColDiag Q δ`.

The proof is in `Library/Steps/Twrot.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-twisted-rotations-m"></a>
**Lean theorem** `ClusterFan.Twisted_rotations_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Twisted_rotations_m : TWLEV.TWONEMAP

def TWLEV.TWONEMAP : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (δ : Equiv.Perm B),
          TWLEV.Keeps χ δ →
            ∀ (k : ℕ) (w : W),
              ROTHOM.HOM (ROTCM.orbitS (P1OF.cpfL cs χ m) {TWLEV.twP χ m (k, w, δ)})
                (Module.finrank ℂ ↥(TWLEV.EigP cs χ m (k, w, δ))) (m * χ.order)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`TWLEV.Keeps`](VERIFY-DEFINITIONS-3.md#def-twlev-keeps), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`TWLEV.twP`](VERIFY-DEFINITIONS-3.md#def-twlev-twp), [`TWLEV.EigP`](VERIFY-DEFINITIONS-3.md#def-twlev-eigp), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Twisted_rotations_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `TWLEV.Keeps χ δ`.

The proof is in `Library/Steps/Twlev.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-twisted-trace-m"></a>
**Lean theorem** `ClusterFan.Twisted_trace_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Twisted_trace_m : TWLEV.TWWHOLE

def TWLEV.TWWHOLE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (δ : Equiv.Perm B),
          TWLEV.Keeps χ δ →
            ∀ (k : ℕ) (w : W),
              (∀ s ∈ P1OF.cpfL cs χ m, Finset.image (TWLEV.twP χ m (k, w, δ)) s ∈ P1OF.cpfL cs χ m) ∧
                ROTHOM.TRACEZ (P1OF.cpfL cs χ m) (TWLEV.twP χ m (k, w, δ)) (Fintype.card B)
                    (Module.finrank ℂ ↥(TWLEV.EigP cs χ m (k, w, δ))) (m * χ.order) ∧
                  (∃ (γ : Equiv.Perm (ROTHOM.Vs (P1OF.cpfL cs χ m))),
                      ∀ (v : ROTHOM.Vs (P1OF.cpfL cs χ m)), ↑(γ v) = TWLEV.twP χ m (k, w, δ) ↑v) ∧
                    ∀ (γ : Equiv.Perm (ROTHOM.Vs (P1OF.cpfL cs χ m))),
                      (∀ (v : ROTHOM.Vs (P1OF.cpfL cs χ m)), ↑(γ v) = TWLEV.twP χ m (k, w, δ) ↑v) →
                        (∃ (f :
                            (k : ℕ) →
                              LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k →ₗ[ℚ]
                                LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k),
                            ROTHOM.IndMap (P1OF.cpfL cs χ m) γ f) ∧
                          ∀
                            (f :
                              (k : ℕ) →
                                LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k →ₗ[ℚ]
                                  LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k),
                            ROTHOM.IndMap (P1OF.cpfL cs χ m) γ f →
                              (LinearMap.trace ℚ
                                    (LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m))
                                      (Fintype.card B)))
                                  (f (Fintype.card B)) =
                                (-1) ^ Fintype.card B *
                                  (-↑(m * χ.order) - 1) ^ Module.finrank ℂ ↥(TWLEV.EigP cs χ m (k, w, δ))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTHOM.IndMap`](VERIFY-DEFINITIONS.md#def-rothom-indmap), [`TWLEV.Keeps`](VERIFY-DEFINITIONS-3.md#def-twlev-keeps), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`ROTHOM.TRACEZ`](VERIFY-DEFINITIONS.md#def-rothom-tracez), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTHOM.Xs`](VERIFY-DEFINITIONS.md#def-rothom-xs), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`TWLEV.twP`](VERIFY-DEFINITIONS-3.md#def-twlev-twp), [`TWLEV.EigP`](VERIFY-DEFINITIONS-3.md#def-twlev-eigp), [`ROTHOM.Vs`](VERIFY-DEFINITIONS.md#def-rothom-vs), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Twisted_trace_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `TWLEV.Keeps χ δ`.

The proof is in `Library/Steps/Twlev.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-8). Status: formal proof.

<a id="thm-clusterfan-lemma-7-15"></a>
**Lean theorem** `ClusterFan.Lemma_7_15` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_7_15 : TWROT.EXTPARK

def TWROT.EXTPARK : Prop :=
∀ (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B),
  F18.IsColDiag Q δ →
    ∃ (φ : Q.G ≃* Q.G),
      (∀ (i : Q.B), φ (Q.cs.simple i) = Q.cs.simple (δ i)) ∧
        ∀ (m : ℕ) [inst : NeZero m] (v : ℕ) (w : Q.G),
          Nat.card
              { p : (Fin m → Q.G) × Set Q.G //
                RT.IsPark Q.cs Q.chi p ∧
                  RT.wact w
                      ((fun (q : (Fin m → Q.G) × Set Q.G) ↦ (fun (i : Fin m) ↦ φ (q.1 i), ⇑φ '' q.2))
                        ((RT.prot Q.chi)^[v] p)) =
                    p } =
            (m * Q.chi.order + 1) ^
              Module.finrank ℂ
                ↥(Module.End.eigenspace
                    (LinearMap.baseChange ℂ
                      ((F16.CoxeterSystem.geometricRepresentation Q.cs) w ∘ₗ Finsupp.lmapDomain ℝ ℝ ⇑δ))
                    (Complex.exp (2 * ↑Real.pi * Complex.I * ↑v / (↑m * ↑Q.chi.order))))
```

Definitions of the project: [`RT.wact`](VERIFY-DEFINITIONS-2.md#def-rt-wact), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.IsColDiag`](VERIFY-DEFINITIONS-2.md#def-f18-iscoldiag), [`RT.prot`](VERIFY-DEFINITIONS-2.md#def-rt-prot), [`RT.IsPark`](VERIFY-DEFINITIONS-2.md#def-rt-ispark), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_7_15' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F18.IsColDiag Q δ`.

The proof is in `Library/Steps/Twrot.lean`, with a hand proof and a fidelity statement in the comments.

## Proposition 8.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-9). Status: formal proof.

Note: m = 1: Theorem_7_14_a and Theorem_7_14_b; m >= 2: Twisted_rotations_m; Proposition_11_30_a, Proposition_11_30_b and Proposition_11_30_c is the case delta = 1.

- `ClusterFan.Theorem_7_14_a`: [statement](#thm-clusterfan-theorem-7-14-a).

- `ClusterFan.Theorem_7_14_b`: [statement](#thm-clusterfan-theorem-7-14-b).

<a id="thm-clusterfan-proposition-11-30-a"></a>
**Lean theorem** `ClusterFan.Proposition_11_30_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_30_a : FCJOINE.FUSSTWO

def FCJOINE.FUSSTWO : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃ (st : B → B) (p : (B →₀ ℝ) × ℕ → ℤ × B) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
            A3EASY.IsStar χ st ∧ (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) ∧ VIII11J.IsRp χ st m p R) ∧
          ∀ (st : B → B),
            A3EASY.IsStar χ st →
              ∀ (p : (B →₀ ℝ) × ℕ → ℤ × B),
                (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) →
                  ∀ (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                    VIII11J.IsRp χ st m p R →
                      (∀ (q : ℤ × W), ∃! θ : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)), FCJOINE.IsRw χ m R q θ) ∧
                        (ROTHOM.HOM (P1OF.cpfL cs χ m) (Fintype.card B) (m * χ.order) ∧
                            ∀ (k : ℤ) (u : W) (g : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                              FCJOINE.IsRw χ m R (k, u) g →
                                (∀ (T : FUSS.FussVtx B → FUSS.FussVtx B),
                                    (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)), T ↑v = ↑(g v)) →
                                      ROTHOM.TRACEZ (P1OF.cpfL cs χ m) T (Fintype.card B)
                                        (Module.finrank ℂ ↥(FCJOINE.kerC cs u (FCJOINE.muM χ m k))) (m * χ.order)) ∧
                                  (∃ (φ :
                                      (k : ℕ) →
                                        LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k →ₗ[ℚ]
                                          LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k),
                                      ROTHOM.IndMap (P1OF.cpfL cs χ m) g φ) ∧
                                    ∀
                                      (φ :
                                        (k : ℕ) →
                                          LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m))
                                              k →ₗ[ℚ]
                                            LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m)) k),
                                      ROTHOM.IndMap (P1OF.cpfL cs χ m) g φ →
                                        (LinearMap.trace ℚ
                                              (LCTRO.H (ROTHOM.Vs (P1OF.cpfL cs χ m)) (ROTHOM.Xs (P1OF.cpfL cs χ m))
                                                (Fintype.card B)))
                                            (φ (Fintype.card B)) =
                                          (-1) ^ Fintype.card B *
                                            (-↑(m * χ.order) - 1) ^
                                              Module.finrank ℂ ↥(FCJOINE.kerC cs u (FCJOINE.muM χ m k))) ∧
                          ∀ (j : ℤ) (w : W) (θ : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                            FCJOINE.IsRw χ m R (j, w) θ →
                              have K := VIII1STEP.OrbG (P1OF.cpfL cs χ m) (Subgroup.zpowers θ);
                              have s := Module.finrank ℂ ↥(FCJOINE.kerC cs w (FCJOINE.muM χ m j));
                              ROTHOM.HOM K s (m * χ.order) ∧
                                LCTRE.rchi K =
                                    -(-↑(m * χ.order) - 1) ^ Module.finrank ℂ ↥(FUSSLEM.AP cs χ m (j, w) - 1).ker ∧
                                  ∀ (k : ℤ) (u : W),
                                    u * w = w * u →
                                      ∀ (g : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
                                        FCJOINE.IsRw χ m R (k, u) g →
                                          ∀ (T : FUSS.FussVtx B → FUSS.FussVtx B),
                                            (∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)), T ↑v = ↑(g v)) →
                                              ROTHOM.TRACE K T s
                                                (Module.finrank ℂ
                                                  ↥(FCJOINE.kerC cs w (FCJOINE.muM χ m j) ⊓
                                                      FCJOINE.kerC cs u (FCJOINE.muM χ m k)))
                                                (m * χ.order)
```

Definitions of the project: [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTHOM.IndMap`](VERIFY-DEFINITIONS.md#def-rothom-indmap), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`VIII11J.IsRp`](VERIFY-DEFINITIONS-3.md#def-viii11j-isrp), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`A3EASY.IsStar`](VERIFY-DEFINITIONS-2.md#def-a3easy-isstar), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`ROTHOM.TRACEZ`](VERIFY-DEFINITIONS.md#def-rothom-tracez), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`FCJOINE.IsRw`](VERIFY-DEFINITIONS-2.md#def-fcjoine-isrw), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTHOM.Xs`](VERIFY-DEFINITIONS.md#def-rothom-xs), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FCJOINE.muM`](VERIFY-DEFINITIONS-2.md#def-fcjoine-mum), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`ROTHOM.Vs`](VERIFY-DEFINITIONS.md#def-rothom-vs), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`FUSSLEM.AP`](VERIFY-DEFINITIONS-2.md#def-fusslem-ap), [`VIII11M.PlOf`](VERIFY-DEFINITIONS-3.md#def-viii11m-plof), [`FCJOINE.kerC`](VERIFY-DEFINITIONS-2.md#def-fcjoine-kerc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_11_30_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-11-30-b"></a>
**Lean theorem** `ClusterFan.Proposition_11_30_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_30_b : ROTLEV.ONEMAP

def ROTLEV.ONEMAP : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (j : ℕ) (u : W),
          ROTHOM.HOM (ROTCM.orbitS (P1OF.cpfL cs χ m) {FUSSRAY.rotT χ m (j, u)})
              (Module.finrank ℂ ↥(ROTLEV.EigC cs χ m (j, u))) (m * χ.order) ∧
            ∀ (k : ℕ) (w : W),
              u * w = w * u →
                ROTHOM.TRACE (ROTCM.orbitS (P1OF.cpfL cs χ m) {FUSSRAY.rotT χ m (j, u)}) (FUSSRAY.rotT χ m (k, w))
                  (Module.finrank ℂ ↥(ROTLEV.EigC cs χ m (j, u)))
                  (Module.finrank ℂ ↥(ROTLEV.EigC cs χ m (j, u) ⊓ ROTLEV.EigC cs χ m (k, w))) (m * χ.order)
```

Definitions of the project: [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`ROTLEV.EigC`](VERIFY-DEFINITIONS-3.md#def-rotlev-eigc), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_11_30_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`.

The proof is in `Library/Steps/Rotlev.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-11-30-c"></a>
**Lean theorem** `ClusterFan.Proposition_11_30_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_11_30_c : FUSSLEM.MAPS
```

This is the same proposition as in `ClusterFan.Theorem_11_26_c`: [statement](#thm-clusterfan-theorem-11-26-c).

```text
'ClusterFan.Proposition_11_30_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fusslem.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Twisted_rotations_m`: [statement](#thm-clusterfan-twisted-rotations-m).

## Example 8.10

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-10). Status: formal proof.

<a id="thm-clusterfan-example-11-28-a"></a>
**Lean theorem** `ClusterFan.Example_11_28_a` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Example_11_28_a : FANONE.RANKONE

def FANONE.RANKONE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 1 →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          ∀ (i : B) (ω : B →₀ ℝ),
            2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) ω = 1 →
              ∀ (z : ℤ → (B →₀ ℝ) × (B →₀ ℝ)),
                (∀ (j : ℤ), z j = (ROTCM.rotL B (Real.pi * ↑j / (2 * ↑m + 2))) (ω, 0)) →
                  ∀ (e : ℤ),
                    (e = if χ.colour i = true then ↑m else 0) →
                      χ.order = 2 ∧
                        ((Finset.image (fun (v : FUSS.FussVtx B) ↦ (v.root, v.colour))
                                  (F16.verts (P1OF.cpfL cs χ m))).card =
                              m + 1 ∧
                            (∀ s ∈ P1OF.cpfL cs χ m, s.card ≤ 1) ∧
                              ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                                ∀ (y : B →₀ ℝ),
                                  { root := v.root, colour := v.colour, pt := y } ∈ F16.verts (P1OF.cpfL cs χ m) ↔
                                    y = ω ∨ y = -ω) ∧
                          Finset.image (fun (v : FUSS.FussVtx B) ↦ P1OF.pos χ m (v.root, v.colour))
                                (F16.verts (P1OF.cpfL cs χ m)) =
                              {p ∈ Finset.range (2 * m + 2) | p % 2 = if χ.colour i = true then 1 else 0} ∧
                            (Set.InjOn z {j : ℤ | 0 ≤ j ∧ j < 4 * ↑m + 4} ∧ ∀ (j : ℤ), z (j + (4 * ↑m + 4)) = z j) ∧
                              (∀ (b : Bool),
                                  Set.BijOn (FUSSRAY.ray χ m b) ↑(F16.verts (P1OF.cpfL cs χ m))
                                    {y : (B →₀ ℝ) × (B →₀ ℝ) |
                                      ∃ (j : ℤ),
                                        0 ≤ j ∧
                                          j < 4 * ↑m + 4 ∧ j % 2 = (e + if b = true then 1 else 0) % 2 ∧ y = z j}) ∧
                                ∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                                  FANONE.IsFan cs χ m Φ →
                                    (F1.facets Φ).card = 4 * m + 4 ∧
                                      {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                                          ∃ c ∈ F1.facets Φ,
                                            K =
                                              F74.coneOf
                                                (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
                                                  FUSSRAY.ray χ m a.cp a.vx)
                                                c} =
                                        {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                                          ∃ (j : ℤ),
                                            0 ≤ j ∧
                                              j < 4 * ↑m + 4 ∧
                                                K =
                                                  {y : (B →₀ ℝ) × (B →₀ ℝ) |
                                                    ∃ (s : ℝ) (t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ y = s • z j + t • z (j + 1)}}
```

Definitions of the project: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_11_28_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B = 1`, `1 ≤ m`, `2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) ω = 1`, `∀ (j : ℤ), z j = (ROTCM.rotL B (Real.pi * ↑j / (2 * ↑m + 2))) (ω, 0)`, `e = if χ.colour i = true then ↑m else 0`.

The proof is in `Library/Steps/Fanone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-11-28-b"></a>
**Lean theorem** `ClusterFan.Example_11_28_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_11_28_b : REM8.DIHM

def REM8.DIHM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∃ (R : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))) (S₁ : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))) (S₂ :
          Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
          (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))), R3EVEN.fuR χ m ↑(R v) = ↑v) ∧
            (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))) (b : Bool),
                (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2)))
                    ((ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m b ↑v)) =
                  FUSSRAY.ray χ m b ↑(R v)) ∧
              (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                  FUSSRAY.cj (FUSSRAY.ray χ m false ↑v) = FUSSRAY.ray χ m false ↑(S₁ v)) ∧
                (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                    FUSSRAY.cj (FUSSRAY.ray χ m true ↑v) = FUSSRAY.ray χ m true ↑(S₂ v)) ∧
                  REM8.IsDih (m * χ.order + 2) R S₁ S₂ ∧
                    ∀ (w : W),
                      ∃ (hw : ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), R3EVEN.fuAct cs w v ∈ F16.verts (P1OF.cpfL cs χ m)),
                        ∀ F ∈ Subgroup.closure {R, S₁},
                          ∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                            ↑(F ⟨R3EVEN.fuAct cs w ↑v, ⋯⟩) = R3EVEN.fuAct cs w ↑(F v)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`REM8.IsDih`](VERIFY-DEFINITIONS-3.md#def-rem8-isdih), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_11_28_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-11-28-c"></a>
**Lean theorem** `ClusterFan.Example_11_28_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_11_28_c : FANGAPBX.RANK1

def FANGAPBX.RANK1 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 1 →
      ∀ (χ : F16.Bicolouring cs),
        (∀ (i : B), χ.colour i = false) →
          ∀ (m : ℕ),
            1 ≤ m →
              ∀ (μ : ℤ → ℂ),
                (∀ (k : ℤ), μ k = Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k) / (2 * ↑m + 2))) →
                  (χ.order = 2 ∧
                      (F16.verts (P1OF.cpfL cs χ m)).card = 2 * m + 2 ∧
                        F1.dim (P1OF.cpfL cs χ m) = 0 ∧
                          ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                            Set.BijOn (fun (i : ℕ) ↦ (FUSSLEM.thP χ m (1, 1))^[i] v) {i : ℕ | i < 2 * m + 2}
                                ↑(F16.verts (P1OF.cpfL cs χ m)) ∧
                              (FUSSLEM.thP χ m (1, 1))^[2 * m + 2] v = v) ∧
                    (∀ (k : ℤ) (u : W),
                        FANGAPBX.Tr0 (P1OF.cpfL cs χ m) (FUSSLEM.thP χ m (k, u))
                          (↑{v ∈ F16.verts (P1OF.cpfL cs χ m) | FUSSLEM.thP χ m (k, u) v = v}.card - 1)) ∧
                      (∀ (k : ℤ),
                          ¬2 * ↑m + 2 ∣ k →
                            FANGAPBX.Tr0 (P1OF.cpfL cs χ m) (FUSSLEM.thP χ m (k, 1)) (-1) ∧
                              (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) 1) -
                                      μ k • 1).ker =
                                  ⊥ ∧
                                -1 =
                                  (-1) ^ Fintype.card B *
                                    (-↑(m * χ.order) - 1) ^
                                      Module.finrank ℂ
                                        ↥(LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) 1) -
                                              μ k • 1).ker) ∧
                        μ (↑m + 1) = -1 ∧
                          (∃! u : W, (F16.CoxeterSystem.geometricRepresentation cs) u = -1) ∧
                            ∀ (u : W),
                              (F16.CoxeterSystem.geometricRepresentation cs) u = -1 →
                                (∀ v ∈ F16.verts (P1OF.cpfL cs χ m), FUSSLEM.thP χ m (↑m + 1, u) v = v) ∧
                                  FANGAPBX.Tr0 (P1OF.cpfL cs χ m) (FUSSLEM.thP χ m (↑m + 1, u)) (2 * ↑m + 1)
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`FANGAPBX.Tr0`](VERIFY-DEFINITIONS-2.md#def-fangapbx-tr0), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.thP`](VERIFY-DEFINITIONS-2.md#def-fusslem-thp), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_11_28_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B = 1`, `∀ (i : B), χ.colour i = false`, `1 ≤ m`, `∀ (k : ℤ), μ k = Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑k) / (2 * ↑m + 2))`.

The proof is in `Library/Steps/Fangapbx.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.11

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-11). Status: formal proof.

<a id="thm-clusterfan-lemma-11-31"></a>
**Lean theorem** `ClusterFan.Lemma_11_31` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_31 : FUSSLEM.L1131

def FUSSLEM.L1131 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (x : W) (l : List (B →₀ ℝ)),
        (∀ b ∈ l, b ∈ F16.roots cs) →
          (List.map (F16.rootRefl cs) l).prod = x →
            FUSSLEM.ell cs x ≤ l.length ∧
              (FUSSLEM.ell cs x = l.length →
                (LinearIndependent ℝ fun (i : Fin l.length) ↦ l.get i) ∧
                  Submodule.span ℝ (Set.range fun (i : Fin l.length) ↦ l.get i) = FUSSLEM.perp M (FUSSLEM.Fx cs x))) ∧
      ∀ (x : W),
        ∃ (l : List (B →₀ ℝ)),
          (∀ b ∈ l, b ∈ F16.roots cs) ∧ (List.map (F16.rootRefl cs) l).prod = x ∧ l.length = FUSSLEM.ell cs x
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSLEM.perp`](VERIFY-DEFINITIONS-2.md#def-fusslem-perp), [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`FUSSLEM.Fx`](VERIFY-DEFINITIONS-2.md#def-fusslem-fx).

```text
'ClusterFan.Lemma_11_31' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fusslem.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.12

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-12). Status: formal proof.

<a id="thm-clusterfan-lemma-11-32"></a>
**Lean theorem** `ClusterFan.Lemma_11_32` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_32 : FUSSLEM.L1132

def FUSSLEM.L1132 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ (a b : ℤ × B),
            FUSSPL.IsPl χ a →
              FUSSPL.IsPl χ b →
                FUSSLEM.Le cs (FUSSLEM.sx χ b * FUSSLEM.sx χ a) (FUSSLEM.gam χ) →
                  FUSSLEM.ell cs (FUSSLEM.sx χ b * FUSSLEM.sx χ a) = 2 →
                    ((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ a)) (FUSSPL.lv χ b) = 0) ∧
          ∀ (st : B → B),
            FUSSLEM.IsStar χ st →
              ∀ (S : Set (ℤ × B)),
                FUSSLEM.IsLab χ st m S →
                  ∀ (s : ℤ),
                    (FUSSLEM.Compat χ st m S ↔
                        FUSSLEM.Le cs (FUSSLEM.qs χ m S s) (FUSSLEM.gam χ) ∧
                          FUSSLEM.ell cs (FUSSLEM.qs χ m S s) = (FUSSLEM.win χ m S s).ncard) ∧
                      (FUSSLEM.Compat χ st m S →
                        (∀ (n : ℕ),
                            ↑n ≤ FUSSLEM.LL χ m →
                              ∀ a ∈ FUSSLEM.win χ m S s,
                                ((F16.CoxeterSystem.geometricRepresentation cs)
                                      (FUSSLEM.dprod (fun (t : ℤ) ↦ FUSSLEM.vp (FUSSLEM.slot χ S t)) s n))
                                    (FUSSPL.lv χ a) =
                                  if a.1 < s + ↑n then
                                    ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSLEM.gam χ)) (FUSSPL.lv χ a)
                                  else FUSSPL.lv χ a) ∧
                          (LinearIndependent ℝ fun (a : ↑(FUSSLEM.win χ m S s)) ↦ FUSSPL.lv χ ↑a) ∧
                            Submodule.span ℝ (FUSSPL.lv χ '' FUSSLEM.win χ m S s) =
                              FUSSLEM.Fx cs ((FUSSLEM.qs χ m S s)⁻¹ * FUSSLEM.gam χ))
```

Definitions of the project: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`FUSSLEM.Le`](VERIFY-DEFINITIONS-2.md#def-fusslem-le), [`FUSSLEM.slot`](VERIFY-DEFINITIONS-2.md#def-fusslem-slot), [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`FUSSLEM.dprod`](VERIFY-DEFINITIONS-2.md#def-fusslem-dprod), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSLEM.vp`](VERIFY-DEFINITIONS-2.md#def-fusslem-vp), [`FUSSLEM.IsLab`](VERIFY-DEFINITIONS-2.md#def-fusslem-islab), [`FUSSLEM.sx`](VERIFY-DEFINITIONS-2.md#def-fusslem-sx), [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell), [`FUSSLEM.win`](VERIFY-DEFINITIONS-2.md#def-fusslem-win), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`FUSSLEM.Fx`](VERIFY-DEFINITIONS-2.md#def-fusslem-fx), [`FUSSLEM.LL`](VERIFY-DEFINITIONS-2.md#def-fusslem-ll), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSSLEM.gam`](VERIFY-DEFINITIONS-2.md#def-fusslem-gam), [`FUSSLEM.qs`](VERIFY-DEFINITIONS-2.md#def-fusslem-qs), [`FUSSLEM.Compat`](VERIFY-DEFINITIONS-2.md#def-fusslem-compat).

```text
'ClusterFan.Lemma_11_32' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fusslem.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 8.13

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-13). Status: formal proof.

<a id="thm-clusterfan-lemma-11-33"></a>
**Lean theorem** `ClusterFan.Lemma_11_33` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_11_33 : FUSSLEM.L1133

def FUSSLEM.L1133 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (v : W),
      FUSSLEM.Le cs v (FUSSLEM.gam χ) →
        ∃! X : Fin χ.order → Finset W,
          (∀ (i : Fin χ.order), X i ⊆ FUSSLEM.TT χ (↑↑i + 1)) ∧
            v = (List.ofFn fun (i : Fin χ.order) ↦ FUSSLEM.vp (X i)).prod ∧
              FUSSLEM.ell cs v = ∑ i : Fin χ.order, (X i).card
```

Definitions of the project: [`FUSSLEM.Le`](VERIFY-DEFINITIONS-2.md#def-fusslem-le), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSLEM.vp`](VERIFY-DEFINITIONS-2.md#def-fusslem-vp), [`FUSSLEM.ell`](VERIFY-DEFINITIONS-2.md#def-fusslem-ell), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSLEM.gam`](VERIFY-DEFINITIONS-2.md#def-fusslem-gam), [`FUSSLEM.TT`](VERIFY-DEFINITIONS-2.md#def-fusslem-tt), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_11_33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FUSSLEM.Le cs v (FUSSLEM.gam χ)`.

The proof is in `Library/Steps/Fusslem.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 8.14

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-8-14). Status: formal proof.

<a id="thm-clusterfan-theorem-11-34-a"></a>
**Lean theorem** `ClusterFan.Theorem_11_34_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_34_a : JOIN68.VI_9_4

def JOIN68.VI_9_4 : Prop :=
∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
  NCCount.IsFinIrrRefl W →
    ∀ (c : ↥W),
      NCCount.IsCoxeterElt W c →
        ∀ (m : ℕ),
          1 ≤ m →
            ∀ (k : ℕ),
              m = k + 1 →
                ∃ (g : Equiv.Perm ↑(C86.RPark W c (k + 1))),
                  (∀ (a : ↑(C86.RPark W c (k + 1))), ↑(g a) = C86.Rgen W c ↑a) ∧
                    g ^ (m * orderOf c) = 1 ∧
                      ∀ (w : ↥W) (v : ℤ),
                        Nat.card { a : ↑(C86.RPark W c (k + 1)) // C86.Ract W w ↑((g ^ v) a) = ↑a } =
                          (m * orderOf c + 1) ^
                            Module.finrank ℂ
                              ↥(Matrix.toLin'
                                    (C86.cM W w -
                                      Complex.exp (2 * ↑Real.pi * Complex.I / (↑m * ↑(orderOf c))) ^ v • 1)).ker
```

Definitions of the project: [`C86.RPark`](VERIFY-DEFINITIONS-3.md#def-c86-rpark), [`C86.Rgen`](VERIFY-DEFINITIONS-3.md#def-c86-rgen), [`C86.Ract`](VERIFY-DEFINITIONS-3.md#def-c86-ract), [`NCCount.IsFinIrrRefl`](VERIFY-DEFINITIONS-3.md#def-nccount-isfinirrrefl), [`C86.cM`](VERIFY-DEFINITIONS-3.md#def-c86-cm), [`NCCount.IsCoxeterElt`](VERIFY-DEFINITIONS-3.md#def-nccount-iscoxeterelt).

```text
'ClusterFan.Theorem_11_34_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `NCCount.IsFinIrrRefl W`, `NCCount.IsCoxeterElt W c`, `1 ≤ m`, `m = k + 1`.

The proof is in `Library/Steps/Join68.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-11-34-b"></a>
**Lean theorem** `ClusterFan.Theorem_11_34_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_11_34_b (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : ↥W)
  (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) (w : ↥W) (v : ℕ) :
  {a : NCCount.PreP W (m + 1) | a ∈ NCCount.Park W c (m + 1) ∧ NCCount.act W w ((NCCount.rho W c)^[v] a) = a}.ncard =
    ((m + 1) * orderOf c + 1) ^ Module.finrank ℂ ↥(NCCount.eigenE W c w (m + 1) v)
```

Definitions of the project: [`NCCount.IsFinIrrRefl`](VERIFY-DEFINITIONS-3.md#def-nccount-isfinirrrefl), [`NCCount.IsCoxeterElt`](VERIFY-DEFINITIONS-3.md#def-nccount-iscoxeterelt), [`NCCount.PreP`](VERIFY-DEFINITIONS-3.md#def-nccount-prep), [`NCCount.Park`](VERIFY-DEFINITIONS-3.md#def-nccount-park), [`NCCount.act`](VERIFY-DEFINITIONS-3.md#def-nccount-act), [`NCCount.rho`](VERIFY-DEFINITIONS-3.md#def-nccount-rho), [`NCCount.eigenE`](VERIFY-DEFINITIONS-3.md#def-nccount-eigene).

```text
'ClusterFan.Theorem_11_34_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `NCCount.IsFinIrrRefl W`, `NCCount.IsCoxeterElt W c`.

The proof is in `Library/Steps/Ncfull.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 9.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-1). Status: formal proof.

Note: the general form: Reducible_groups; the last sentence: Theorem_7_3_a and Theorem_7_3_b.

<a id="thm-clusterfan-theorem-7-3-a"></a>
**Lean theorem** `ClusterFan.Theorem_7_3_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_3_a : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Theorem_7_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-3-b"></a>
**Lean theorem** `ClusterFan.Theorem_7_3_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_3_b : FANPERM.UNIT_FANPERM

def FANPERM.UNIT_FANPERM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (D : L85Cyc.Blocks cs χ) (T : F16.CPFVtx B → F16.CPFVtx B)
  (π : Equiv.Perm ((a : D.A) × D.J a)),
  Set.BijOn T ↑(F16.verts (F16.cpf cs χ)) ↑(F16.verts (F16.cpf cs χ)) →
    (∀ s ⊆ F16.verts (F16.cpf cs χ), s ∈ F16.cpf cs χ ↔ Finset.image T s ∈ F16.cpf cs χ) →
      (∀ (i : (a : D.A) × D.J a),
          ∀ v ∈ F16.verts (F16.cpf (D.Q i.fst).cs (D.Q i.fst).chi),
            ∃ v' ∈ F16.verts (F16.cpf (D.Q (π i).fst).cs (D.Q (π i).fst).chi),
              T (D.emb i.fst i.snd v) = D.emb (π i).fst (π i).snd v') →
        (∀ (i : (a : D.A) × D.J a),
            ∃ (m : ℕ),
              ∃ F ∈ Submonoid.closure {F16.Rx (D.Q ((π ^ m) i).fst).chi, F16.Sx (D.Q ((π ^ m) i).fst).chi},
                ∃ (u : (D.Q ((π ^ m) i).fst).G),
                  ∀ v ∈ F16.verts (F16.cpf (D.Q ((π ^ m) i).fst).cs (D.Q ((π ^ m) i).fst).chi),
                    T^[Function.minimalPeriod (⇑π) i] (D.emb ((π ^ m) i).fst ((π ^ m) i).snd v) =
                      D.emb ((π ^ m) i).fst ((π ^ m) i).snd (F (F16.act (D.Q ((π ^ m) i).fst).cs u v))) →
          F1.IsPure (F16.orbitC (F16.cpf cs χ) T) ∧ F1.IsCM (F16.orbitC (F16.cpf cs χ) T)
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`L85Cyc.Blocks.emb`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks-emb), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder).

```text
'ClusterFan.Theorem_7_3_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `Set.BijOn T ↑(F16.verts (F16.cpf cs χ)) ↑(F16.verts (F16.cpf cs χ))`, `∀ s ⊆ F16.verts (F16.cpf cs χ), s ∈ F16.cpf cs χ ↔ Finset.image T s ∈ F16.cpf cs χ`, `∀ (i : (a : D.A) × D.J a), ∀ v ∈ F16.verts (F16.cpf (D.Q i.fst).cs (D.Q i.fst).chi), ∃ v' ∈ F16.verts (F16.cpf (D.Q (π i).fst).cs (D.Q (π i).fst).chi), T (D.emb i.fst i.snd v) = D.emb (π i).fst (π i).snd v'`, `∀ (i : (a : D.A) × D.J a), ∃ (m : ℕ), ∃ F ∈ Submonoid.closure {F16.Rx (D.Q ((π ^ m) i).fst).chi, F16.Sx (D.Q ((π ^ m) i).fst).chi}, ∃ (u : (D.Q ((π ^ m) i).fst).G), ∀ v ∈ F16.verts (F16.cpf (D.Q ((π ^ m) i).fst).cs (D.Q ((π ^ m) i).fst).chi), T^[Function.minimalPeriod (⇑π) i] (D.emb ((π ^ m) i).fst ((π ^ m) i).snd v) = D.emb ((π ^ m) i).fst ((π ^ m) i).snd (F (F16.act (D.Q ((π ^ m) i).fst).cs u v))`.

The proof is in `Library/Steps/Fanperm.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-reducible-groups"></a>
**Lean theorem** `ClusterFan.Reducible_groups` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Reducible_groups : FANRED.UNIT_FANRED

def FANRED.UNIT_FANRED : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (D : L85Cyc.Blocks cs χ) (T : F16.CPFVtx B → F16.CPFVtx B)
  (π : Equiv.Perm ((a : D.A) × D.J a)),
  Set.BijOn T ↑(F16.verts (F16.cpf cs χ)) ↑(F16.verts (F16.cpf cs χ)) →
    (∀ s ⊆ F16.verts (F16.cpf cs χ), s ∈ F16.cpf cs χ ↔ Finset.image T s ∈ F16.cpf cs χ) →
      (∀ (i : (a : D.A) × D.J a),
          ∀ v ∈ F16.verts (F16.cpf (D.Q i.fst).cs (D.Q i.fst).chi),
            ∃ v' ∈ F16.verts (F16.cpf (D.Q (π i).fst).cs (D.Q (π i).fst).chi),
              T (D.emb i.fst i.snd v) = D.emb (π i).fst (π i).snd v') →
        (∀ (i : (a : D.A) × D.J a),
            ∃ (n : ℕ) (S : F16.CPFVtx (D.Q ((π ^ n) i).fst).B → F16.CPFVtx (D.Q ((π ^ n) i).fst).B),
              FANRED.IsRet (D.Q ((π ^ n) i).fst) S ∧
                ∀ v ∈ F16.verts (F16.cpf (D.Q ((π ^ n) i).fst).cs (D.Q ((π ^ n) i).fst).chi),
                  T^[Function.minimalPeriod (⇑π) i] (D.emb ((π ^ n) i).fst ((π ^ n) i).snd v) =
                    D.emb ((π ^ n) i).fst ((π ^ n) i).snd (S v)) →
          F1.IsPure (F16.orbitC (F16.cpf cs χ) T) ∧ F1.IsCM (F16.orbitC (F16.cpf cs χ) T)
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANRED.IsRet`](VERIFY-DEFINITIONS-2.md#def-fanred-isret), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`L85Cyc.Blocks.emb`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks-emb), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder).

```text
'ClusterFan.Reducible_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `Set.BijOn T ↑(F16.verts (F16.cpf cs χ)) ↑(F16.verts (F16.cpf cs χ))`, `∀ s ⊆ F16.verts (F16.cpf cs χ), s ∈ F16.cpf cs χ ↔ Finset.image T s ∈ F16.cpf cs χ`, `∀ (i : (a : D.A) × D.J a), ∀ v ∈ F16.verts (F16.cpf (D.Q i.fst).cs (D.Q i.fst).chi), ∃ v' ∈ F16.verts (F16.cpf (D.Q (π i).fst).cs (D.Q (π i).fst).chi), T (D.emb i.fst i.snd v) = D.emb (π i).fst (π i).snd v'`, `∀ (i : (a : D.A) × D.J a), ∃ (n : ℕ) (S : F16.CPFVtx (D.Q ((π ^ n) i).fst).B → F16.CPFVtx (D.Q ((π ^ n) i).fst).B), FANRED.IsRet (D.Q ((π ^ n) i).fst) S ∧ ∀ v ∈ F16.verts (F16.cpf (D.Q ((π ^ n) i).fst).cs (D.Q ((π ^ n) i).fst).chi), T^[Function.minimalPeriod (⇑π) i] (D.emb ((π ^ n) i).fst ((π ^ n) i).snd v) = D.emb ((π ^ n) i).fst ((π ^ n) i).snd (S v)`.

The proof is in `Library/Steps/Fanred.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 9.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-2). Status: formal proof.

<a id="thm-clusterfan-theorem-7-7"></a>
**Lean theorem** `ClusterFan.Theorem_7_7` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_7 : FANGAPA.T77

def FANGAPA.T77 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] [inst_2 : Group W] [inst_3 : Finite W] (M : CoxeterMatrix B)
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (D : L85Cyc.Blocks cs χ)
  (k : (a : D.A) → ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))),
  (∀ (a : D.A), F74.IsDecoration (D.Q a).cs (D.Q a).chi (k a)) →
    ∀ (g : (B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ),
      (∀ (x y : B →₀ ℝ),
          ((F16.CoxeterMatrix.geometricForm M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm M) x) y) →
        (∀ (w : W),
            ∃ (w' : W),
              ∀ (y : B →₀ ℝ),
                g (((F16.CoxeterSystem.geometricRepresentation cs) w) y) =
                  ((F16.CoxeterSystem.geometricRepresentation cs) w') (g y)) →
          (∃ (π : Equiv.Perm ((a : D.A) × D.J a)) (e : (a : D.A) × D.J a → Bool), SGX.GTyp D g π e) ∧
            ∀ (π : Equiv.Perm ((a : D.A) × D.J a)) (e : (a : D.A) × D.J a → Bool),
              SGX.GTyp D g π e →
                ∀ (c : (a : D.A) × D.J a → Bool) (j : (a : D.A) × D.J a → ℤ),
                  (∀ (i : (a : D.A) × D.J a), j i % 2 = ↑(e i).toNat) →
                    ∀ (b : Bool),
                      (∃ (T : F16.CPFVtx B → F16.CPFVtx B), FANGAPA.IsGamZ D k g π c j b T) ∧
                        ∀ (T : F16.CPFVtx B → F16.CPFVtx B),
                          FANGAPA.IsGamZ D k g π c j b T →
                            REFLX.IsIsoOn (F16.cpf cs χ) (F16.cpf cs χ) T ∧
                              F1.IsPure (F16.orbitC (F16.cpf cs χ) T) ∧ F1.IsCM (F16.orbitC (F16.cpf cs χ) T)
```

Definitions of the project: [`REFLX.IsIsoOn`](VERIFY-DEFINITIONS-3.md#def-reflx-isisoon), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`SGX.GTyp`](VERIFY-DEFINITIONS-3.md#def-sgx-gtyp), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANGAPA.IsGamZ`](VERIFY-DEFINITIONS-2.md#def-fangapa-isgamz), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `∀ (a : D.A), F74.IsDecoration (D.Q a).cs (D.Q a).chi (k a)`, `∀ (x y : B →₀ ℝ), ((F16.CoxeterMatrix.geometricForm M) (g x)) (g y) = ((F16.CoxeterMatrix.geometricForm M) x) y`, `∀ (w : W), ∃ (w' : W), ∀ (y : B →₀ ℝ), g (((F16.CoxeterSystem.geometricRepresentation cs) w) y) = ((F16.CoxeterSystem.geometricRepresentation cs) w') (g y)`.

The proof is in `Library/Steps/Fangapa.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 9.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-3). Status: formal proof.

<a id="thm-clusterfan-corollary-7-8-a"></a>
**Lean theorem** `ClusterFan.Corollary_7_8_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_7_8_a : FANGAPB.COR78

def FANGAPB.COR78 : Prop :=
∀ (Q : F18.CoxFactor) (H : Set (ℤ × Q.G)) (s : ℤ),
  s = F1.dim (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) + 1 →
    s = ↑(Module.finrank ℂ ↥(FANGAPB.EH Q.chi H)) ∧
      ∀ A ∈ ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H),
        ↑A.card ≤ s ∧
          ∃ (n : ℕ),
            FANGAPB.Top (F1.link (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) A) (s - ↑A.card - 1) n
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANGAPB.Top`](VERIFY-DEFINITIONS-2.md#def-fangapb-top), [`FANGAPB.EH`](VERIFY-DEFINITIONS.md#def-fangapb-eh), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`FANGAPB.Th`](VERIFY-DEFINITIONS.md#def-fangapb-th).

```text
'ClusterFan.Corollary_7_8_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `s = F1.dim (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) + 1`.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-corollary-7-8-b"></a>
**Lean theorem** `ClusterFan.Corollary_7_8_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_7_8_b : FCJOINB.LINKWEDGE

def FCJOINB.LINKWEDGE : Prop :=
∀ (Q : F18.CoxFactor) (H : Set (ℤ × Q.G)) (s : ℤ),
  s = F1.dim (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) + 1 →
    ∀ A ∈ ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H),
      ↑A.card ≤ s ∧
        Nonempty
          (ContinuousMap.HomotopyEquiv
            (P7C55S.Realization (F1.link (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) A))
            (P7C55S.SphereWedge (s - ↑A.card - 1)
              (Module.finrank ℤ
                (F1.homology (F1.link (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) A)
                  (s - ↑A.card - 1)))))
```

Definitions of the project: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`FANGAPB.Th`](VERIFY-DEFINITIONS.md#def-fangapb-th), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Corollary_7_8_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `s = F1.dim (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)) + 1`, `A ∈ ROTCM.orbitS (F16.cpf Q.cs Q.chi) (FANGAPB.Th Q.chi H)`.

The proof is in `Library/Steps/Fcjoinb.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 9.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-4). Status: formal proof.

<a id="thm-clusterfan-lemma-7-9"></a>
**Lean theorem** `ClusterFan.Lemma_7_9` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_7_9 : E4AB.UNIT_E4AB

def E4AB.UNIT_E4AB : Prop :=
∀ (B W : Type) [inst : Fintype B] (M : CoxeterMatrix B) [inst_1 : Group W] [inst_2 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (B' W' : Type) [inst_3 : Fintype B'] (M' : CoxeterMatrix B')
  [inst_4 : Group W'] [inst_5 : Finite W'] (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs') (e : B' → B),
  Function.Injective e →
    (∀ (k l : B'), M'.M k l = M.M (e k) (e l)) →
      (∀ (k : B'), χ'.colour k = χ.colour (e k)) →
        (∀ (b : B →₀ ℝ),
            (∃ b' ∈ F16.aPos cs', Finsupp.mapDomain e b' = b) ↔
              b ∈ F16.aPos cs ∧ ∀ (k : B), (∀ (k' : B'), e k' ≠ k) → b k = 0) ∧
          ∀ a' ∈ F16.aPos cs',
            ∀ b' ∈ F16.aPos cs', F16.Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ F16.Compat χ' a' b'
```

Definitions of the project: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat).

```text
'ClusterFan.Lemma_7_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `Finite W'`, `Function.Injective e`, `∀ (k l : B'), M'.M k l = M.M (e k) (e l)`, `∀ (k : B'), χ'.colour k = χ.colour (e k)`.

The proof is in `Library/Steps/E4ab.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 9.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-5). Status: formal proof.

<a id="thm-clusterfan-lemma-7-10"></a>
**Lean theorem** `ClusterFan.Lemma_7_10` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_7_10 : ROTLINKS.UNIT_ROTLINKS

def ROTLINKS.UNIT_ROTLINKS : Prop :=
ROTLINKS.LINKS ∧
  ROTLINKS.SPLITS ∧
    ROTLINKS.PRODUCT ∧
      ROTLINKS.ROWFORM ∧
        ROTLINKS.PERIODFORM ∧
          ROTLINKS.WFORM ∧
            (ROTLINKS.ONECOMP → ROTLINKS.LINKFORM) ∧ (ROTLINKS.RETURNS → ROTLINKS.TWISTS → ROTLINKS.ONECOMP)
```

Definitions of the project: [`ROTLINKS.SPLITS`](VERIFY-DEFINITIONS-3.md#def-rotlinks-splits), [`ROTLINKS.PRODUCT`](VERIFY-DEFINITIONS-3.md#def-rotlinks-product), [`ROTLINKS.RETURNS`](VERIFY-DEFINITIONS-3.md#def-rotlinks-returns), [`ROTLINKS.WFORM`](VERIFY-DEFINITIONS-3.md#def-rotlinks-wform), [`ROTLINKS.LINKS`](VERIFY-DEFINITIONS-3.md#def-rotlinks-links), [`ROTLINKS.PERIODFORM`](VERIFY-DEFINITIONS-3.md#def-rotlinks-periodform), [`ROTLINKS.ROWFORM`](VERIFY-DEFINITIONS-3.md#def-rotlinks-rowform).

```text
'ClusterFan.Lemma_7_10' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rotlinks.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 9.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-6). Status: formal proof.

Note: the earlier part (4) is now in Theorem 9.7.

<a id="thm-clusterfan-theorem-7-11"></a>
**Lean theorem** `ClusterFan.Theorem_7_11` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_11 : FANGAPB.THM711

def FANGAPB.THM711 : Prop :=
∀ (Q : F18.CoxFactor) (j : ℤ) (u : Q.G),
  ∀ A ∈ FANGAPB.KZ Q (j, u),
    ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
        ∀ (s : ℕ),
          s = Module.finrank ℂ ↥(FANGAPB.thZ Q.chi (j, u) - 1).ker →
            (∃ (π : Equiv.Perm (Fin pres.r)),
                ∀ (k : Fin pres.r),
                  Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u)) (FANGAPB.Wc Q pres k) =
                    FANGAPB.Wc Q pres (π k)) ∧
              (∀ (π : Equiv.Perm (Fin pres.r)),
                  (∀ (k : Fin pres.r),
                      Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u)) (FANGAPB.Wc Q pres k) =
                        FANGAPB.Wc Q pres (π k)) →
                    (∀ (k : Fin pres.r),
                        Finset.image (Finset.image (FANGAPB.rowZ Q.chi (j, u)))
                              (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres k) =
                            ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres (π k) ∧
                          Set.BijOn (FANGAPB.rowZ Q.chi (j, u))
                            ↑(F16.verts (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres k))
                            ↑(F16.verts (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres (π k)))) ∧
                      ∃ (n : Fin pres.r → ℕ),
                        (∀ (k : Fin pres.r),
                            FANGAPB.Top
                              (F16.orbitC (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres k)
                                (FANGAPB.rowZ Q.chi (j, u))^[Function.minimalPeriod (⇑π) k])
                              (↑(FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k) - 1) (n k)) ∧
                          ∀ (R : Finset (Fin pres.r)),
                            ROTLINKS.IsReps π R →
                              (A.card + ∑ k ∈ R, FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k = s ∧
                                  Module.finrank ℤ
                                      (F1.homology (F1.link (FANGAPB.KZ Q (j, u)) A) (↑s - ↑A.card - 1)) =
                                    ∏ k ∈ R, n k) ∧
                                (((∀ k ∈ R,
                                      FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k = 0 ∨
                                        ∃ (e : ℤ) (w : (pres.Q k).G),
                                          ∀ x ∈ F16.verts (F16.cpf (pres.Q k).cs (pres.Q k).chi),
                                            (FANGAPB.rowZ Q.chi (j, u))^[Function.minimalPeriod (⇑π) k]
                                                (Φ (toLex ⟨k, x⟩)) =
                                              Φ (toLex ⟨k, FANGAPB.rowZ (pres.Q k).chi (e, w) x⟩)) ∨
                                    ∀ k ∈ R, ↑Q.chi.order + 2 ∣ j * ↑(Function.minimalPeriod (⇑π) k)) →
                                  Module.finrank ℤ
                                      (F1.homology (F1.link (FANGAPB.KZ Q (j, u)) A) (↑s - ↑A.card - 1)) =
                                    ∏ k ∈ R,
                                      ((pres.Q k).chi.order + 1) ^
                                        FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k)) ∧
                (j = 0 →
                  s = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation Q.cs) u - 1).ker ∧
                    A.card +
                          ∑ k : Fin pres.r,
                            Module.finrank ℝ
                              ↥(((F16.CoxeterSystem.geometricRepresentation Q.cs) u - 1).ker ⊓ FANGAPB.Vc Q pres k) =
                        s ∧
                      Module.finrank ℤ (F1.homology (F1.link (FANGAPB.KZ Q (j, u)) A) (↑s - ↑A.card - 1)) =
                        ∏ k : Fin pres.r,
                          ((pres.Q k).chi.order + 1) ^
                            Module.finrank ℝ
                              ↥(((F16.CoxeterSystem.geometricRepresentation Q.cs) u - 1).ker ⊓ FANGAPB.Vc Q pres k))
```

Definitions of the project: [`FANGAPB.dl`](VERIFY-DEFINITIONS-2.md#def-fangapb-dl), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FANGAPB.thZ`](VERIFY-DEFINITIONS-2.md#def-fangapb-thz), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTLINKS.lkPart`](VERIFY-DEFINITIONS-3.md#def-rotlinks-lkpart), [`FANGAPB.Top`](VERIFY-DEFINITIONS-2.md#def-fangapb-top), [`FANGAPB.Vc`](VERIFY-DEFINITIONS-2.md#def-fangapb-vc), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`FANGAPB.Wc`](VERIFY-DEFINITIONS-2.md#def-fangapb-wc), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Theorem_7_11' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `A ∈ FANGAPB.KZ Q (j, u)`, `ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ`, `s = Module.finrank ℂ ↥(FANGAPB.thZ Q.chi (j, u) - 1).ker`.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 9.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-7). Status: formal proof.

Note: the last sentence is a clause of Theorem_7_11.

<a id="thm-clusterfan-theorem-7-16-a"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_a : FCJOINE.ALLLINKS

def FCJOINE.ALLLINKS : Prop :=
∀ (Q : F18.CoxFactor) (j : ℤ) (u : Q.G),
  ∀ A ∈ FANGAPB.KZ Q (j, u),
    (∃ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
        ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ) ∧
      ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
        ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
          ∀ (s : ℕ),
            s = Module.finrank ℂ ↥(FANGAPB.thZ Q.chi (j, u) - 1).ker →
              (∃ (π : Equiv.Perm (Fin pres.r)),
                  ∀ (k : Fin pres.r),
                    Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u)) (FANGAPB.Wc Q pres k) =
                      FANGAPB.Wc Q pres (π k)) ∧
                ∀ (π : Equiv.Perm (Fin pres.r)),
                  (∀ (k : Fin pres.r),
                      Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u)) (FANGAPB.Wc Q pres k) =
                        FANGAPB.Wc Q pres (π k)) →
                    (∃ (R : Finset (Fin pres.r)), ROTLINKS.IsReps π R) ∧
                      (∀ (k : Fin pres.r),
                          FANGAPB.Top
                            (F16.orbitC (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres k)
                              (FANGAPB.rowZ Q.chi (j, u))^[Function.minimalPeriod (⇑π) k])
                            (↑(FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k) - 1)
                            (((pres.Q k).chi.order + 1) ^
                              FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k)) ∧
                        (∀ (k : Fin pres.r) (n : ℕ),
                            FANGAPB.Top
                                (F16.orbitC (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres k)
                                  (FANGAPB.rowZ Q.chi (j, u))^[Function.minimalPeriod (⇑π) k])
                                (↑(FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k) - 1) n →
                              n =
                                ((pres.Q k).chi.order + 1) ^
                                  FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k) ∧
                          ∀ (R : Finset (Fin pres.r)),
                            ROTLINKS.IsReps π R →
                              A.card + ∑ k ∈ R, FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k = s ∧
                                FANGAPB.Top (F1.link (FANGAPB.KZ Q (j, u)) A) (↑s - ↑A.card - 1)
                                  (∏ k ∈ R,
                                    ((pres.Q k).chi.order + 1) ^
                                      FANGAPB.dl Q pres (j, u) (Function.minimalPeriod (⇑π) k) k)
```

Definitions of the project: [`FANGAPB.dl`](VERIFY-DEFINITIONS-2.md#def-fangapb-dl), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`FANGAPB.thZ`](VERIFY-DEFINITIONS-2.md#def-fangapb-thz), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTLINKS.lkPart`](VERIFY-DEFINITIONS-3.md#def-rotlinks-lkpart), [`FANGAPB.Top`](VERIFY-DEFINITIONS-2.md#def-fangapb-top), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`FANGAPB.Wc`](VERIFY-DEFINITIONS-2.md#def-fangapb-wc), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_16_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `A ∈ FANGAPB.KZ Q (j, u)`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-16-b"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_b : ROTLINKS.LINKFORM

def ROTLINKS.LINKFORM : Prop :=
∀ (Q : F18.CoxFactor) (j : ℕ) (u : Q.G),
  ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u)),
    ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
        ∀ (π : Equiv.Perm (Fin pres.r)),
          ROTLINKS.IsCompPerm Q pres u π →
            ∀ (R : Finset (Fin pres.r)), ROTLINKS.IsReps π R → ROTLINKS.FormAt Q j u A pres π R
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.IsCompPerm`](VERIFY-DEFINITIONS-3.md#def-rotlinks-iscompperm), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTLINKS.FormAt`](VERIFY-DEFINITIONS-3.md#def-rotlinks-format).

```text
'ClusterFan.Theorem_7_16_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))`, `ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ`, `ROTLINKS.IsCompPerm Q pres u π`, `ROTLINKS.IsReps π R`.

The proof is in `Library/Steps/Linkfull.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-16-c"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_c : ROTLINKS.ONECOMP

def ROTLINKS.ONECOMP : Prop :=
∀ (Q : F18.CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (F16.CPFVtx Q.B)) (pres : F18.ParaPres Q.B Q.G)
  (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
  ROTLINKS.LinkSplit Q t pres Φ →
    Finset.image (ROTCM.rowT Q.chi (j, u)) t = t →
      ∀ (c : Fin pres.r),
        (∀ (g : (pres.Q c).G), ∃ (g' : (pres.Q c).G), u * (pres.iota c) g * u⁻¹ = (pres.iota c) g') →
          LCTRE.rchi (F16.orbitC (ROTLINKS.lkPart Q t pres c) (ROTCM.rowT Q.chi (j, u))) =
            -(-↑(pres.Q c).chi.order - 1) ^ ROTLINKS.sC Q pres c (j, u)
```

Definitions of the project: [`ROTLINKS.sC`](VERIFY-DEFINITIONS-3.md#def-rotlinks-sc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTLINKS.lkPart`](VERIFY-DEFINITIONS-3.md#def-rotlinks-lkpart), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_16_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `ROTLINKS.LinkSplit Q t pres Φ`, `Finset.image (ROTCM.rowT Q.chi (j, u)) t = t`, `∀ (g : (pres.Q c).G), ∃ (g' : (pres.Q c).G), u * (pres.iota c) g * u⁻¹ = (pres.iota c) g'`.

The proof is in `Library/Steps/Linkfull.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-16-d"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_d : LINKRANK.NONREALTWISTS

def LINKRANK.NONREALTWISTS : Prop :=
∀ (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B),
  F18.IsColDiag Q δ →
    ¬LINKRANK.IsRowTwist Q δ →
      ∀ (k : ℕ),
        ¬(δ * δ = 1 ∧ Q.chi.order + 2 ∣ 2 * k) →
          ∀ (w : Q.G) (s : ℕ),
            F1.dim
                  (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                    ROTCM.rowT Q.chi (k, w) (F18.dact δ v)) =
                ↑s - 1 →
              LCTRE.rchi
                  (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                    ROTCM.rowT Q.chi (k, w) (F18.dact δ v)) =
                -(-↑Q.chi.order - 1) ^ s
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.IsColDiag`](VERIFY-DEFINITIONS-2.md#def-f18-iscoldiag), [`F18.dact`](VERIFY-DEFINITIONS-2.md#def-f18-dact), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`LINKRANK.IsRowTwist`](VERIFY-DEFINITIONS-2.md#def-linkrank-isrowtwist), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_16_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F18.IsColDiag Q δ`, `¬LINKRANK.IsRowTwist Q δ`, `¬(δ * δ = 1 ∧ Q.chi.order + 2 ∣ 2 * k)`, `F1.dim (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ ROTCM.rowT Q.chi (k, w) (F18.dact δ v)) = ↑s - 1`.

The proof is in `Library/Steps/Linkfull.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-16-e"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_e : ROTLINKS.TWISTS

def ROTLINKS.TWISTS : Prop :=
∀ (Q : F18.CoxFactor) (k : ℕ) (w : Q.G) (δ : Equiv.Perm Q.B),
  F18.IsColDiag Q δ →
    ∀ (s : ℕ),
      F1.dim (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ ROTCM.rowT Q.chi (k, w) (F18.dact δ v)) =
          ↑s - 1 →
        LCTRE.rchi
            (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ ROTCM.rowT Q.chi (k, w) (F18.dact δ v)) =
          -(-↑Q.chi.order - 1) ^ s
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.IsColDiag`](VERIFY-DEFINITIONS-2.md#def-f18-iscoldiag), [`F18.dact`](VERIFY-DEFINITIONS-2.md#def-f18-dact), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_7_16_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F18.IsColDiag Q δ`, `F1.dim (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ ROTCM.rowT Q.chi (k, w) (F18.dact δ v)) = ↑s - 1`.

The proof is in `Library/Steps/Linkfull.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-16-f"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_f : ROTLINKS.UNIT_ROTLINKS
```

This is the same proposition as in `ClusterFan.Lemma_7_10`: [statement](#thm-clusterfan-lemma-7-10).

```text
'ClusterFan.Theorem_7_16_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rotlinks.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-7-16-g"></a>
**Lean theorem** `ClusterFan.Theorem_7_16_g` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_7_16_g : FANGAPB.UNIT_FANGAPB

def FANGAPB.UNIT_FANGAPB : Prop :=
FANGAPB.MAPS ∧
  FANGAPB.MAIN1 ∧
    FANGAPB.THMD ∧ FANGAPB.THM71 ∧ FANGAPB.COR78 ∧ FANGAPB.THM711 ∧ FANGAPB.FIXW ∧ FANGAPB.CONJ ∧ FANGAPB.NEGJ
```

Definitions of the project: [`FANGAPB.MAPS`](VERIFY-DEFINITIONS-2.md#def-fangapb-maps), [`FANGAPB.FIXW`](VERIFY-DEFINITIONS-2.md#def-fangapb-fixw).

```text
'ClusterFan.Theorem_7_16_g' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Theorem_7_11`: [statement](#thm-clusterfan-theorem-7-11).

## Example 9.8

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-8). Status: formal proof.

<a id="thm-clusterfan-example-7-12"></a>
**Lean theorem** `ClusterFan.Example_7_12` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_7_12 : FANGAPBX.EX712

def FANGAPBX.EX712 : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  (∀ (i : Fin 3), cs.simple i = Equiv.swap i.castSucc i.succ) →
    ∀ (ω : Fin 3 → Fin 3 →₀ ℝ),
      F74.IsFundamentalWeights (CoxeterMatrix.A 3) ω →
        ∀ (st : Fin 3 → Fin 3),
          FANJOIN.IsStar cs st →
            ∀ (t : ℤ),
              FANPLACE.Pl χ (t, 1) →
                ∀ (w0 : Equiv.Perm (Fin 4)) (v : F16.CPFVtx (Fin 3)) (A : Finset (F16.AtomOf (F16.CPFVtx (Fin 3)))),
                  w0 = F16.longest cs Set.univ →
                    v = FANJOIN.cl χ st (t, 1) ((1 / 2) • ω 1) →
                      A = {{ val := {v} }} →
                        (χ.order = 4 ∧
                            ((F16.CoxeterSystem.geometricRepresentation cs) w0) ((1 / 2) • ω 1) = -((1 / 2) • ω 1) ∧
                              st 1 = 1 ∧
                                ((F16.CoxeterSystem.geometricRepresentation cs) w0) (F16.simpleRoot 0) =
                                    -F16.simpleRoot 2 ∧
                                  ((F16.CoxeterSystem.geometricRepresentation cs) w0) (F16.simpleRoot 2) =
                                      -F16.simpleRoot 0 ∧
                                    ((F16.CoxeterSystem.geometricRepresentation cs) w0) (F16.simpleRoot 1) =
                                      -F16.simpleRoot 1) ∧
                          (∀ (g : Equiv.Perm (Fin 4)) (y : Fin 3 →₀ ℝ),
                              y = ((F16.CoxeterSystem.geometricRepresentation cs) g) ((1 / 2) • ω 1) →
                                FANGAPB.rowZ χ (3, 1) (FANJOIN.cl χ st (t, 1) y) = FANJOIN.cl χ st (t + 6, 1) y ∧
                                  FANJOIN.cl χ st (t + 6, 1) y = FANJOIN.cl χ st (t, 1) (-y)) ∧
                            (v ∈ F16.verts (F16.cpf cs χ) ∧
                                FANGAPB.rowZ χ (3, w0) v = v ∧
                                  A ∈ FANGAPB.KZ (FANGAPBX.QA cs χ) (3, w0) ∧
                                    A.biUnion F16.AtomOf.val = {v} ∧ A.card = 1) ∧
                              (F18.stabF cs {v} = Subgroup.closure {cs.simple 0, cs.simple 2} ∧
                                  cs.simple 0 * cs.simple 2 = cs.simple 2 * cs.simple 0 ∧
                                    cs.simple 0 ≠ cs.simple 2 ∧
                                      cs.simple 0 ≠ 1 ∧
                                        cs.simple 2 ≠ 1 ∧
                                          cs.simple 0 * cs.simple 0 = 1 ∧
                                            cs.simple 2 * cs.simple 2 = 1 ∧ Nat.card ↥(F18.stabF cs {v}) = 4) ∧
                                ((∃ (pres : F18.ParaPres (FANGAPBX.QA cs χ).B (FANGAPBX.QA cs χ).G) (Φ :
                                      F18.PVtx pres → F16.CPFVtx (FANGAPBX.QA cs χ).B),
                                      ROTLINKS.LinkSplit (FANGAPBX.QA cs χ) {v} pres Φ) ∧
                                    ∀ (pres : F18.ParaPres (FANGAPBX.QA cs χ).B (FANGAPBX.QA cs χ).G)
                                      (Φ : F18.PVtx pres → F16.CPFVtx (FANGAPBX.QA cs χ).B),
                                      ROTLINKS.LinkSplit (FANGAPBX.QA cs χ) {v} pres Φ →
                                        pres.r = 2 ∧
                                          (∃ (k : Fin pres.r),
                                              FANGAPB.Wc (FANGAPBX.QA cs χ) pres k = Subgroup.zpowers (cs.simple 0)) ∧
                                            (∃ (k : Fin pres.r),
                                                FANGAPB.Wc (FANGAPBX.QA cs χ) pres k =
                                                  Subgroup.zpowers (cs.simple 2)) ∧
                                              (∀ (k : Fin pres.r),
                                                  (FANGAPB.Wc (FANGAPBX.QA cs χ) pres k =
                                                          Subgroup.zpowers (cs.simple 0) ∧
                                                        FANGAPB.Vc (FANGAPBX.QA cs χ) pres k = ℝ ∙ F16.simpleRoot 0 ∨
                                                      FANGAPB.Wc (FANGAPBX.QA cs χ) pres k =
                                                          Subgroup.zpowers (cs.simple 2) ∧
                                                        FANGAPB.Vc (FANGAPBX.QA cs χ) pres k = ℝ ∙ F16.simpleRoot 2) ∧
                                                    (pres.Q k).chi.order = 2 ∧
                                                      Module.finrank ℝ ↥(FANGAPB.Vc (FANGAPBX.QA cs χ) pres k) = 1) ∧
                                                ∀ (π : Equiv.Perm (Fin pres.r)),
                                                  (∀ (k : Fin pres.r),
                                                      Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj w0))
                                                          (FANGAPB.Wc (FANGAPBX.QA cs χ) pres k) =
                                                        FANGAPB.Wc (FANGAPBX.QA cs χ) pres (π k)) →
                                                    ∀ (k : Fin pres.r),
                                                      π k ≠ k ∧
                                                        π (π k) = k ∧
                                                          Function.minimalPeriod (⇑π) k = 2 ∧
                                                            FANGAPB.dl (FANGAPBX.QA cs χ) pres (3, w0)
                                                                  (Function.minimalPeriod (⇑π) k) k =
                                                                1 ∧
                                                              A.card +
                                                                    FANGAPB.dl (FANGAPBX.QA cs χ) pres (3, w0)
                                                                      (Function.minimalPeriod (⇑π) k) k =
                                                                  Module.finrank ℂ ↥(FANGAPB.thZ χ (3, w0) - 1).ker ∧
                                                                ↑χ.order + 2 ∣ 3 * ↑(Function.minimalPeriod (⇑π) k) ∧
                                                                  ((pres.Q k).chi.order + 1) ^
                                                                      FANGAPB.dl (FANGAPBX.QA cs χ) pres (3, w0)
                                                                        (Function.minimalPeriod (⇑π) k) k =
                                                                    3) ∧
                                  (ROTHOM.zeta χ ^ 6 = -1 ∧
                                      FANGAPB.thZ χ (3, w0) =
                                          -LinearMap.baseChange ℂ
                                              ((F16.CoxeterSystem.geometricRepresentation cs) w0) ∧
                                        (FANGAPB.thZ χ (3, w0)) (1 ⊗ₜ[ℝ] F16.simpleRoot 0) =
                                            1 ⊗ₜ[ℝ] F16.simpleRoot 2 ∧
                                          (FANGAPB.thZ χ (3, w0)) (1 ⊗ₜ[ℝ] F16.simpleRoot 2) =
                                              1 ⊗ₜ[ℝ] F16.simpleRoot 0 ∧
                                            (FANGAPB.thZ χ (3, w0)) (1 ⊗ₜ[ℝ] F16.simpleRoot 1) =
                                                1 ⊗ₜ[ℝ] F16.simpleRoot 1 ∧
                                              FANGAPB.thZ χ (3, w0) ^ 2 = 1 ∧
                                                Module.finrank ℂ ↥(FANGAPB.thZ χ (3, w0) - 1).ker = 2) ∧
                                    FANGAPB.Top (F1.link (FANGAPB.KZ (FANGAPBX.QA cs χ) (3, w0)) A) 0 3 ∧
                                      (F16.verts (F1.link (FANGAPB.KZ (FANGAPBX.QA cs χ) (3, w0)) A)).card = 4
```

Definitions of the project: [`FANGAPB.dl`](VERIFY-DEFINITIONS-2.md#def-fangapb-dl), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`F18.stabF`](VERIFY-DEFINITIONS-2.md#def-f18-stabf), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANGAPB.thZ`](VERIFY-DEFINITIONS-2.md#def-fangapb-thz), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FANGAPBX.QA`](VERIFY-DEFINITIONS-2.md#def-fangapbx-qa), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANJOIN.IsStar`](VERIFY-DEFINITIONS-2.md#def-fanjoin-isstar), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`ROTHOM.zeta`](VERIFY-DEFINITIONS.md#def-rothom-zeta), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANJOIN.cl`](VERIFY-DEFINITIONS-2.md#def-fanjoin-cl), [`FANGAPB.Top`](VERIFY-DEFINITIONS-2.md#def-fangapb-top), [`FANGAPB.Vc`](VERIFY-DEFINITIONS-2.md#def-fangapb-vc), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`FANGAPB.Wc`](VERIFY-DEFINITIONS-2.md#def-fangapb-wc), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_7_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `∀ (i : Fin 3), cs.simple i = Equiv.swap i.castSucc i.succ`, `F74.IsFundamentalWeights (CoxeterMatrix.A 3) ω`, `FANJOIN.IsStar cs st`, `FANPLACE.Pl χ (t, 1)`, `w0 = F16.longest cs Set.univ`, `v = FANJOIN.cl χ st (t, 1) ((1 / 2) • ω 1)`, `A = {{ val := {v} }}`.

The proof is in `Library/Steps/Fangapbx.lean`, with a hand proof and a fidelity statement in the comments.

- `ClusterFan.Theorem_7_16_a`: [statement](#thm-clusterfan-theorem-7-16-a).

- `ClusterFan.Theorem_7_16_b`: [statement](#thm-clusterfan-theorem-7-16-b).

- `ClusterFan.Theorem_7_16_c`: [statement](#thm-clusterfan-theorem-7-16-c).

- `ClusterFan.Theorem_7_16_d`: [statement](#thm-clusterfan-theorem-7-16-d).

- `ClusterFan.Theorem_7_16_e`: [statement](#thm-clusterfan-theorem-7-16-e).

- `ClusterFan.Theorem_7_16_f`: [statement](#thm-clusterfan-theorem-7-16-f).

- `ClusterFan.Theorem_7_16_g`: [statement](#thm-clusterfan-theorem-7-16-g).

## Proposition 9.9

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-9-9). Status: formal proof.

<a id="thm-clusterfan-proposition-7-13-a"></a>
**Lean theorem** `ClusterFan.Proposition_7_13_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_7_13_a : FCJOIND.LINKROT

def FCJOIND.LINKROT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∃ (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsFundamentalWeights M ω ∧ F74.IsDecoration cs χ k) ∧
        ∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
              F74.IsDecoration cs χ k →
                ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
                  (∀ t ∈ D, cs.IsReflection t) →
                    Y = ROTCM.fixSet cs D →
                      ∀ (H : Set (ℤ × W)),
                        (∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) p.2) Y = Y) →
                          ∀ (s : ℕ),
                            s = Module.finrank ℂ ↥(VIII1STEP.eigE χ Y H) →
                              1 ≤ s →
                                F1.IsPure (FCJOIND.KP χ Y H) ∧
                                  F1.dim (FCJOIND.KP χ Y H) = ↑s - 1 ∧
                                    FCJOIND.Setting χ k (FCJOIND.KP χ Y H) (FCJOIND.ER χ Y H) s ∧
                                      ∀ (β : Module.Basis (Fin (s + s)) ℝ ↥(FCJOIND.ER χ Y H))
                                        (Λ : FCJOIND.Zc (FCJOIND.KP χ Y H) s → FCJOIND.Zc (FCJOIND.KP χ Y H) s → ℤ),
                                        FCJOIND.IsLk β (FCJOIND.rhoP χ k (FCJOIND.ER χ Y H)) (FCJOIND.KP χ Y H) Λ →
                                          FCJOIND.Perfect2 Λ ∧ FCJOIND.RotSym χ Λ
```

Definitions of the project: [`FCJOIND.Zc`](VERIFY-DEFINITIONS-2.md#def-fcjoind-zc), [`FCJOIND.IsLk`](VERIFY-DEFINITIONS-2.md#def-fcjoind-islk), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII1STEP.eigE`](VERIFY-DEFINITIONS-3.md#def-viii1step-eige), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`FCJOIND.Setting`](VERIFY-DEFINITIONS-2.md#def-fcjoind-setting), [`FCJOIND.RotSym`](VERIFY-DEFINITIONS-2.md#def-fcjoind-rotsym), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FCJOIND.ER`](VERIFY-DEFINITIONS-2.md#def-fcjoind-er), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FCJOIND.KP`](VERIFY-DEFINITIONS-2.md#def-fcjoind-kp), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FCJOIND.Perfect2`](VERIFY-DEFINITIONS-2.md#def-fcjoind-perfect2), [`FCJOIND.rhoP`](VERIFY-DEFINITIONS-2.md#def-fcjoind-rhop), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_7_13_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fcjoind.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-7-13-b"></a>
**Lean theorem** `ClusterFan.Proposition_7_13_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_7_13_b : FCJOINB.LINKCPF

def FCJOINB.LINKCPF : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    1 ≤ Fintype.card B →
      ∀ (χ : F16.Bicolouring cs),
        (∃ (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsFundamentalWeights M ω ∧ F74.IsDecoration cs χ k) ∧
          ∀ (ω : B → B →₀ ℝ),
            F74.IsFundamentalWeights M ω →
              ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                F74.IsDecoration cs χ k →
                  (∀ v ∈ F16.verts (F16.cpf cs χ),
                      (F16.Sx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                          F74.xiRay χ k { half := false, vtx := F16.Sx χ v } =
                            FANZETA.conj (F74.xiRay χ k { half := false, vtx := v })) ∧
                        F16.SRx χ v ∈ F16.verts (F16.cpf cs χ) ∧
                          F74.xiRay χ k { half := true, vtx := F16.SRx χ v } =
                            FANZETA.conj (F74.xiRay χ k { half := true, vtx := v })) ∧
                    ∀ (β : Module.Basis (Fin (Fintype.card B + Fintype.card B)) ℝ ((B →₀ ℝ) × (B →₀ ℝ))),
                      (∀ (l : ↥(F1.bd (F16.cpf cs χ) (↑(Fintype.card B) - 1) (↑(Fintype.card B) - 2)).ker →ₗ[ℤ] ℤ),
                          (∃ (x : Finset (F16.CPFVtx B) → ℤ),
                              LINKC.CycX (F16.cpf cs χ) (Fintype.card B) x ∧
                                (∀ (z : Finset (F16.CPFVtx B) → ℤ)
                                    (hz : LINKC.CycX (F16.cpf cs χ) (Fintype.card B) z),
                                    FCJOINB.Lam cs χ ω k β x z =
                                      l ⟨fun (s : ↥(F1.faces (F16.cpf cs χ) (↑(Fintype.card B) - 1))) ↦ z ↑s, hz⟩) ∧
                                  ∀ (y : Finset (F16.CPFVtx B) → ℤ),
                                    LINKC.CycX (F16.cpf cs χ) (Fintype.card B) y →
                                      (∀ (z : Finset (F16.CPFVtx B) → ℤ)
                                          (hz : LINKC.CycX (F16.cpf cs χ) (Fintype.card B) z),
                                          FCJOINB.Lam cs χ ω k β y z =
                                            l
                                              ⟨fun (s : ↥(F1.faces (F16.cpf cs χ) (↑(Fintype.card B) - 1))) ↦ z ↑s,
                                                hz⟩) →
                                        ∀ s ∈ LINKC.topX (F16.cpf cs χ) (Fintype.card B), y s = x s) ∧
                            ∃ (x : Finset (F16.CPFVtx B) → ℤ),
                              LINKC.CycX (F16.cpf cs χ) (Fintype.card B) x ∧
                                (∀ (z : Finset (F16.CPFVtx B) → ℤ)
                                    (hz : LINKC.CycX (F16.cpf cs χ) (Fintype.card B) z),
                                    FCJOINB.Lam cs χ ω k β z x =
                                      l ⟨fun (s : ↥(F1.faces (F16.cpf cs χ) (↑(Fintype.card B) - 1))) ↦ z ↑s, hz⟩) ∧
                                  ∀ (y : Finset (F16.CPFVtx B) → ℤ),
                                    LINKC.CycX (F16.cpf cs χ) (Fintype.card B) y →
                                      (∀ (z : Finset (F16.CPFVtx B) → ℤ)
                                          (hz : LINKC.CycX (F16.cpf cs χ) (Fintype.card B) z),
                                          FCJOINB.Lam cs χ ω k β z y =
                                            l
                                              ⟨fun (s : ↥(F1.faces (F16.cpf cs χ) (↑(Fintype.card B) - 1))) ↦ z ↑s,
                                                hz⟩) →
                                        ∀ s ∈ LINKC.topX (F16.cpf cs χ) (Fintype.card B), y s = x s) ∧
                        ∀ (x z : Finset (F16.CPFVtx B) → ℤ),
                          LINKC.CycX (F16.cpf cs χ) (Fintype.card B) x →
                            LINKC.CycX (F16.cpf cs χ) (Fintype.card B) z →
                              ((∃ (q : (B →₀ ℝ) × (B →₀ ℝ)),
                                    LINKG.Gen (Fintype.card B) (F74.xiRay χ k)
                                      (LINKC.AX F74.XiVtx.mk (F16.cpf cs χ) false ∪
                                        LINKC.AX F74.XiVtx.mk (F16.cpf cs χ) true)
                                      q) ∧
                                  ∀ (q : (B →₀ ℝ) × (B →₀ ℝ)),
                                    LINKG.Gen (Fintype.card B) (F74.xiRay χ k)
                                        (LINKC.AX F74.XiVtx.mk (F16.cpf cs χ) false ∪
                                          LINKC.AX F74.XiVtx.mk (F16.cpf cs χ) true)
                                        q →
                                      FCJOINB.Lam cs χ ω k β x z =
                                        ∑ s ∈ LINKC.topX (F16.cpf cs χ) (Fintype.card B),
                                          ∑ t ∈ LINKC.topX (F16.cpf cs χ) (Fintype.card B),
                                            if
                                                LINKG.Hit (Fintype.card B) (F74.xiRay χ k) q
                                                  (Finset.image (F74.XiVtx.mk false) s)
                                                  (Finset.image (F74.XiVtx.mk true) t) then
                                              (-1) ^ Fintype.card B *
                                                    LINKG.sgJ β (F74.xiRay χ k) (Finset.image (F74.XiVtx.mk false) s)
                                                      (Finset.image (F74.XiVtx.mk true) t) *
                                                  x s *
                                                z t
                                            else 0) ∧
                                (LINKC.CycX (F16.cpf cs χ) (Fintype.card B) (FCJOINB.psh cs χ (F16.Rx χ) z) ∧
                                    FCJOINB.Lam cs χ ω k β x z =
                                      (-1) ^ Fintype.card B *
                                        FCJOINB.Lam cs χ ω k β (FCJOINB.psh cs χ (F16.Rx χ) z) x) ∧
                                  (∀ (w : W),
                                      LINKC.CycX (F16.cpf cs χ) (Fintype.card B) (FCJOINB.psh cs χ (F16.act cs w) x) ∧
                                        FCJOINB.Lam cs χ ω k β (FCJOINB.psh cs χ (F16.act cs w) x)
                                            (FCJOINB.psh cs χ (F16.act cs w) z) =
                                          FCJOINB.Lam cs χ ω k β x z) ∧
                                    LINKC.CycX (F16.cpf cs χ) (Fintype.card B) (FCJOINB.psh cs χ (F16.Sx χ) x) ∧
                                      LINKC.CycX (F16.cpf cs χ) (Fintype.card B) (FCJOINB.psh cs χ (F16.SRx χ) z) ∧
                                        FCJOINB.Lam cs χ ω k β (FCJOINB.psh cs χ (F16.Sx χ) x)
                                            (FCJOINB.psh cs χ (F16.SRx χ) z) =
                                          (-1) ^ Fintype.card B * FCJOINB.Lam cs χ ω k β x z
```

Definitions of the project: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`LINKC.AX`](VERIFY-DEFINITIONS-2.md#def-linkc-ax), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LINKG.sgJ`](VERIFY-DEFINITIONS-2.md#def-linkg-sgj), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`LINKG.Hit`](VERIFY-DEFINITIONS-2.md#def-linkg-hit), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`LINKB.xiOrd`](VERIFY-DEFINITIONS-2.md#def-linkb-xiord), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`FCJOINB.Lam`](VERIFY-DEFINITIONS-2.md#def-fcjoinb-lam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`LINKC.topX`](VERIFY-DEFINITIONS-2.md#def-linkc-topx), [`FANZETA.conj`](VERIFY-DEFINITIONS.md#def-fanzeta-conj), [`FCJOINB.psh`](VERIFY-DEFINITIONS-2.md#def-fcjoinb-psh), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`LINKC.CycX`](VERIFY-DEFINITIONS-2.md#def-linkc-cycx), [`LINKG.Gen`](VERIFY-DEFINITIONS-2.md#def-linkg-gen), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Proposition_7_13_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ Fintype.card B`.

The proof is in `Library/Steps/Fcjoinb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-7-13-c"></a>
**Lean theorem** `ClusterFan.Proposition_7_13_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_7_13_c : LINKG.UNIT_LINKG

def LINKG.UNIT_LINKG : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] (n : ℕ),
  1 ≤ n →
    ∀ (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι),
      LINKG.TwoClass n ρ Φ A1 A2 →
        LINKG.WellDefined n β ρ Φ A1 A2 ∧
          LINKG.G1 n β ρ Φ A1 A2 ∧
            LINKG.G2 n β ρ Φ A1 A2 ∧
              LINKG.G3 n β ρ Φ A1 A2 ∧ LINKG.G3K n β ρ Φ A1 A2 ∧ LINKG.G4 n β ρ Φ A1 A2 ∧ LINKG.G5 n β ρ Φ A1 A2
```

Definitions of the project: [`LINKG.G2`](VERIFY-DEFINITIONS-2.md#def-linkg-g2), [`LINKG.G4`](VERIFY-DEFINITIONS-2.md#def-linkg-g4), [`LINKG.WellDefined`](VERIFY-DEFINITIONS-2.md#def-linkg-welldefined), [`LINKG.G1`](VERIFY-DEFINITIONS-2.md#def-linkg-g1), [`LINKG.G5`](VERIFY-DEFINITIONS-2.md#def-linkg-g5), [`LINKG.TwoClass`](VERIFY-DEFINITIONS-2.md#def-linkg-twoclass), [`LINKG.G3K`](VERIFY-DEFINITIONS-2.md#def-linkg-g3k), [`LINKG.G3`](VERIFY-DEFINITIONS-2.md#def-linkg-g3).

```text
'ClusterFan.Proposition_7_13_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ n`, `LINKG.TwoClass n ρ Φ A1 A2`.

The proof is in `Library/Steps/Linkg.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-7-13-d"></a>
**Lean theorem** `ClusterFan.Proposition_7_13_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_7_13_d : LINKC.UNIT_LINKD

def LINKC.UNIT_LINKD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (D : Set W) (H : Set (ℕ × W)),
          ROTCM.orbitS (ROTCM.cpfOn cs χ (ROTCM.fixSet cs D)) (ROTCM.rowT χ '' H) =
              LINKC.KH cs χ ((fun (g : W) ↦ (0, g)) '' D ∪ H) ∧
            (ROTCM.fixSet cs D).prod (ROTCM.fixSet cs D) ⊓ ROTCM.rowFix χ H =
              ROTCM.rowFix χ ((fun (g : W) ↦ (0, g)) '' D ∪ H)) ∧
        ∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
              F74.IsDecoration cs χ k →
                ∀ (H : Set (ℕ × W)),
                  (∃ (s : ℕ), Module.finrank ℝ ↥(ROTCM.rowFix χ H) = s + s) ∧
                    (∀ A ∈ F16.verts (LINKC.KH cs χ H),
                        ∀ (b : Bool),
                          ↑(LINKC.rH χ k H (LINKC.mkL b A)) = ∑ v ∈ A.val, F74.xiRay χ k { half := b, vtx := v }) ∧
                      (∀ A ∈ F16.verts (LINKC.KH cs χ H),
                          LINKC.RA χ A ∈ F16.verts (LINKC.KH cs χ H) ∧
                            FANZETA.zmul χ ↑(LINKC.rH χ k H (LINKC.mkL false A)) =
                                ↑(LINKC.rH χ k H (LINKC.mkL true A)) ∧
                              FANZETA.zmul χ ↑(LINKC.rH χ k H (LINKC.mkL true A)) =
                                ↑(LINKC.rH χ k H (LINKC.mkL false (LINKC.RA χ A)))) ∧
                        ∀ (s : ℕ),
                          1 ≤ s →
                            ∀ (β : Module.Basis (Fin (s + s)) ℝ ↥(ROTCM.rowFix χ H)), LINKC.FixedForm cs χ ω k H s β
```

Definitions of the project: [`LINKC.FixedForm`](VERIFY-DEFINITIONS-2.md#def-linkc-fixedform), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`LINKC.KH`](VERIFY-DEFINITIONS-2.md#def-linkc-kh), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANZETA.zmul`](VERIFY-DEFINITIONS.md#def-fanzeta-zmul), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`LINKC.RA`](VERIFY-DEFINITIONS-2.md#def-linkc-ra), [`LINKC.mkL`](VERIFY-DEFINITIONS-2.md#def-linkc-mkl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`LINKC.rH`](VERIFY-DEFINITIONS-2.md#def-linkc-rh), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTCM.rowFix`](VERIFY-DEFINITIONS-3.md#def-rotcm-rowfix), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Proposition_7_13_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Linkd.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-7-13-e"></a>
**Lean theorem** `ClusterFan.Proposition_7_13_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_7_13_e : FANGAPB.UNIT_FANGAPB
```

This is the same proposition as in `ClusterFan.Theorem_7_16_g`: [statement](#thm-clusterfan-theorem-7-16-g).

```text
'ClusterFan.Proposition_7_13_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-proposition-7-13-f"></a>
**Lean theorem** `ClusterFan.Proposition_7_13_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Proposition_7_13_f : FANZETA.UNIT_FANZETA
```

This is the same proposition as in `ClusterFan.Theorem_B_d`: [entry 1.10](VERIFY.md#entry-1-10).

```text
'ClusterFan.Proposition_7_13_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanzeta.lean`, with a hand proof and a fidelity statement in the comments.

## Section 10.1, "The complexes"

The text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-10-1). This is no numbered statement. Status: formal proof.

Note: not a numbered statement: the part "The complexes" of Section 10.1, for every m >= 1. The definitions of the cited paper are written in `Library/Steps/PrintCmp.lean`; Lean cannot check that they are those of that paper.

<a id="thm-clusterfan-section-10-1-complexes"></a>
**Lean theorem** `ClusterFan.Section_10_1_complexes` (import `ClusterFan.Separate`). New in this release.

```lean
theorem ClusterFan.Section_10_1_complexes : PRINTCMP.UNIT_PRINTCMP

def PRINTCMP.UNIT_PRINTCMP : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ((∃ (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop), PRINTCMP.IsComp χ m C) ∧
            ∀ (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop),
              PRINTCMP.IsComp χ m C → ∀ a ∈ FUSS.labelsM cs m, ∀ b ∈ FUSS.labelsM cs m, C a b ↔ P1OF.CompatP χ m a b) ∧
          ∀ (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop),
            PRINTCMP.IsComp χ m C →
              (∀ (f : Finset ((B →₀ ℝ) × ℕ)),
                  PRINTCMP.IsDel cs m C f →
                    (∃! p : W, PRINTCMP.IsPi χ f p) ∧
                      ∀ (p : W),
                        PRINTCMP.IsPi χ f p →
                          ∀ (w : W),
                            w ∈ PRINTCMP.Wbar χ p ↔
                              ∀ b ∈ f,
                                ((F16.CoxeterSystem.geometricRepresentation cs) w) (P1OF.lamL χ b) = P1OF.lamL χ b) ∧
                (∃ (Φ : Set W × Finset ((B →₀ ℝ) × ℕ) → Finset (FUSS.FussVtx B)),
                    (∀ (f : Finset ((B →₀ ℝ) × ℕ)),
                        PRINTCMP.IsDel cs m C f →
                          ∀ (p : W),
                            PRINTCMP.IsPi χ f p →
                              ∀ (g : W) (v : FUSS.FussVtx B),
                                v ∈ Φ ((fun (x : W) => g * x) '' PRINTCMP.Wbar χ p, f) ↔
                                  ∃ b ∈ f,
                                    v =
                                      { root := b.1, colour := b.2,
                                        pt := ((F16.CoxeterSystem.geometricRepresentation cs) g) (P1OF.lamL χ b) }) ∧
                      Set.BijOn Φ (PRINTCMP.FacesD χ m C) ↑(P1OF.cpfL cs χ m) ∧
                        (∀ x ∈ PRINTCMP.FacesD χ m C, ∀ y ∈ PRINTCMP.FacesD χ m C, Φ x ⊆ Φ y ↔ PRINTCMP.LeD x y) ∧
                          ∀ (u : W),
                            ∀ x ∈ PRINTCMP.FacesD χ m C,
                              PRINTCMP.actD u x ∈ PRINTCMP.FacesD χ m C ∧
                                ∀ (v : FUSS.FussVtx B), v ∈ Φ x ↔ P1BLK.actVtx cs u v ∈ Φ (PRINTCMP.actD u x)) ∧
                  (m = 1 →
                    ∀ (s : Finset (F16.CPFVtx B)),
                      s ∈ F16.cpf cs χ ↔
                        ∃ t ∈ P1OF.cpfL cs χ m,
                          ∀ (v : FUSS.FussVtx B), v ∈ t ↔ ∃ u ∈ s, v = { root := u.root, colour := 1, pt := u.pt })
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`PRINTCMP.IsComp`](VERIFY-DEFINITIONS-7.md#def-printcmp-iscomp), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`P1OF.CompatP`](VERIFY-DEFINITIONS.md#def-p1of-compatp), [`PRINTCMP.IsDel`](VERIFY-DEFINITIONS-7.md#def-printcmp-isdel), [`PRINTCMP.IsPi`](VERIFY-DEFINITIONS-7.md#def-printcmp-ispi), [`PRINTCMP.Wbar`](VERIFY-DEFINITIONS-7.md#def-printcmp-wbar), [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`PRINTCMP.FacesD`](VERIFY-DEFINITIONS-7.md#def-printcmp-facesd), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`PRINTCMP.LeD`](VERIFY-DEFINITIONS-7.md#def-printcmp-led), [`PRINTCMP.actD`](VERIFY-DEFINITIONS-7.md#def-printcmp-actd), [`P1BLK.actVtx`](VERIFY-DEFINITIONS-7.md#def-p1blk-actvtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

```text
'ClusterFan.Section_10_1_complexes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to it.

The proof is in `Library/Steps/PrintCmp.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 11.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-11-1). Status: formal proof.

<a id="thm-clusterfan-theorem-12-1"></a>
**Lean theorem** `ClusterFan.Theorem_12_1` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_12_1 : FANUNIQ.FANDET

def FANUNIQ.FANDET : Prop :=
∀ (U : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [FiniteDimensional ℝ U] (ι : Type)
  [inst_3 : LinearOrder ι] (ρ : ι → U) (K₁ K₂ : Finset (Finset ι)) (n₁ n₂ : ℕ),
  Disjoint (F16.verts K₁) (F16.verts K₂) →
    (∀ s ∈ K₁, s.card ≤ n₁) →
      (∀ s ∈ K₂, s.card ≤ n₂) →
        n₁ + n₂ = Module.finrank ℝ U →
          ∀ (X X' : Finset (Finset ι)), FANUNIQ.IsFanOn ρ K₁ K₂ X → FANUNIQ.IsFanOn ρ K₁ K₂ X' → X = X'
```

Definitions of the project: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FANUNIQ.IsFanOn`](VERIFY-DEFINITIONS-2.md#def-fanuniq-isfanon).

```text
'ClusterFan.Theorem_12_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `FiniteDimensional ℝ U`, `Disjoint (F16.verts K₁) (F16.verts K₂)`, `∀ s ∈ K₁, s.card ≤ n₁`, `∀ s ∈ K₂, s.card ≤ n₂`, `n₁ + n₂ = Module.finrank ℝ U`, `FANUNIQ.IsFanOn ρ K₁ K₂ X`, `FANUNIQ.IsFanOn ρ K₁ K₂ X'`.

The proof is in `Library/Steps/Fanuniq.lean`, with a hand proof and a fidelity statement in the comments.

## Definition 11.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-11-2). Status: definition, nothing to prove.

<a id="thm-clusterfan-definition-12-2"></a>
**Lean theorem** `ClusterFan.Definition_12_2` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Definition_12_2 : FANUNIQ.UNIT_FANUNIQ

def FANUNIQ.UNIT_FANUNIQ : Prop :=
FANUNIQ.FANDET ∧ FANUNIQ.LABUNIQ
```


```text
'ClusterFan.Definition_12_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fanuniq.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 11.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-11-3). Status: formal proof.

Note: (1), (2): Theorem_12_3_a, Theorem_12_3_b and Theorem_12_3_c; (3): Positive_factors.

<a id="thm-clusterfan-theorem-12-3-a"></a>
**Lean theorem** `ClusterFan.Theorem_12_3_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_12_3_a : FANUNIQ.LABUNIQ

def FANUNIQ.LABUNIQ : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ (Φ Φ' : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
            F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ →
              (∀ (b : Bool) (s : Finset (FUSS.FussVtx B)),
                  Finset.image (FUSSRED.Cop.mk b) s ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m) →
                F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ' →
                  (∀ (b : Bool) (s : Finset (FUSS.FussVtx B)),
                      Finset.image (FUSSRED.Cop.mk b) s ∈ Φ' ↔ s ∈ P1OF.cpfL cs χ m) →
                    Φ = Φ') ∧
          (∀ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
              (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
              FANUNIQ.LabFan cs χ m r X →
                ∃ (e : ℝ),
                  (e = 1 ∨ e = -1) ∧
                    ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                      ∀ (b : Bool), ∃ (k : ℝ), 0 < k ∧ r { cp := b, vx := v } = k • e • FUSSRAY.ray χ m b v) ∧
            (∀ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
                (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))))
                (r' : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
                (X' : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANUNIQ.LabFan cs χ m r X →
                  FANUNIQ.LabFan cs χ m r' X' →
                    X = X' ∧
                      (∃ (e : ℝ),
                          (e = 1 ∨ e = -1) ∧
                            ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                              ∀ (b : Bool),
                                ∃ (k : ℝ), 0 < k ∧ r' { cp := b, vx := v } = k • e • r { cp := b, vx := v }) ∧
                        {C : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X, C = F74.coneOf r c} =
                          {C : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X', C = F74.coneOf r' c}) ∧
              (∀ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
                  (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                  FANUNIQ.LabFan cs χ m r X →
                    FANUNIQ.LabFan cs χ m (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ -r a) X) ∧
                (2 ≤ m →
                  ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                    FANUNIQ.LabFan cs χ m (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ)
```

Definitions of the project: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANUNIQ.LabFan`](VERIFY-DEFINITIONS-2.md#def-fanuniq-labfan), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

```text
'ClusterFan.Theorem_12_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fanuniq.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-12-3-b"></a>
**Lean theorem** `ClusterFan.Theorem_12_3_b` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Theorem_12_3_b : FCJOINF.LABELLED

def FCJOINF.LABELLED : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (st : B → B),
          FUSSLEM.IsStar χ st →
            (∃ (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANUNIQ.LabFan cs χ m (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) X ∧
                  {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                      ∃ c ∈ X,
                        σ = F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c} =
                    VIII11M.Fanm χ st m) ∧
              ∀ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ))
                (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANUNIQ.LabFan cs χ m r X →
                  {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X, σ = F74.coneOf r c} = VIII11M.Fanm χ st m ∧
                    ∃ (e : ℝ),
                      (e = 1 ∨ e = -1) ∧
                        ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                          ∀ (ν : Bool), ∃ (t : ℝ), 0 < t ∧ r { cp := ν, vx := v } = t • e • FUSSRAY.ray χ m ν v
```

Definitions of the project: [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANUNIQ.LabFan`](VERIFY-DEFINITIONS-2.md#def-fanuniq-labfan), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

```text
'ClusterFan.Theorem_12_3_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `2 ≤ m`, `FUSSLEM.IsStar χ st`.

The proof is in `Library/Steps/Fcjoinf.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-12-3-c"></a>
**Lean theorem** `ClusterFan.Theorem_12_3_c` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Theorem_12_3_c : FANONE.EXACTLYONE

def FANONE.EXACTLYONE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∃! Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))), FANONE.IsFan cs χ m Φ) ∧
          (∀ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
              FANONE.IsFan cs χ m Φ →
                FANUNIQ.LabFan cs χ m (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ) ∧
            ∃! 𝒞 : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))),
              ∃ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)) (X :
                Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANUNIQ.LabFan cs χ m r X ∧ 𝒞 = {C : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X, C = F74.coneOf r c}
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANUNIQ.LabFan`](VERIFY-DEFINITIONS-2.md#def-fanuniq-labfan), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

```text
'ClusterFan.Theorem_12_3_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fanone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-positive-factors"></a>
**Lean theorem** `ClusterFan.Positive_factors` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Positive_factors : FANPOSFAC.UNIT_FANPOSFAC

def FANPOSFAC.UNIT_FANPOSFAC : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (r : FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)) (e : ℝ),
          e = 1 ∨ e = -1 →
            (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                ∀ (ν : Bool), ∃ (t : ℝ), 0 < t ∧ r { cp := ν, vx := v } = t • e • FUSSRAY.ray χ m ν v) →
              ∃ (X : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
                FANUNIQ.LabFan cs χ m r X ∧
                  (2 ≤ m →
                      ∀ (st : B → B),
                        FUSSLEM.IsStar χ st →
                          {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X, σ = F74.coneOf r c} = VIII11M.Fanm χ st m) ∧
                    (m = 1 →
                      ∀ (ω : B → B →₀ ℝ),
                        F74.IsFundamentalWeights M ω →
                          ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                            F74.IsDecoration cs χ k →
                              {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ c ∈ X, σ = F74.coneOf r c} = FANZETA.cones cs χ ω k)
```

Definitions of the project: [`FUSSLEM.IsStar`](VERIFY-DEFINITIONS.md#def-fusslem-isstar), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANUNIQ.LabFan`](VERIFY-DEFINITIONS-2.md#def-fanuniq-labfan), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Positive_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`, `e = 1 ∨ e = -1`, `∀ v ∈ F16.verts (P1OF.cpfL cs χ m), ∀ (ν : Bool), ∃ (t : ℝ), 0 < t ∧ r { cp := ν, vx := v } = t • e • FUSSRAY.ray χ m ν v`.

The proof is in `Library/Steps/Fanposfac.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 12.1

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-1). Status: formal proof.

Note: part (4) of the earlier Theorem 9.4.

<a id="thm-clusterfan-theorem-9-4-a"></a>
**Lean theorem** `ClusterFan.Theorem_9_4_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_4_a : JOIN68.VIII_9_4

def JOIN68.VIII_9_4 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B ≤ 2 →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          have ρ := fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx;
          Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧
            ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
              F74.IsCompleteFan ⊤ ρ Φ ∧
                ((∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)), {a} ∈ Φ ↔ a.vx ∈ F16.verts (P1OF.cpfL cs χ m)) ∧
                    ∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)),
                      a.vx ∈ F16.verts (P1OF.cpfL cs χ m) →
                        ρ a ≠ 0 ∧
                          ∀ (a' : FUSSRED.Cop Bool (FUSS.FussVtx B)),
                            a'.vx ∈ F16.verts (P1OF.cpfL cs χ m) → ∀ (t : ℝ), 0 < t → ρ a = t • ρ a' → a = a') ∧
                  (∀ (ν : Bool),
                      ∀ A ⊆ F16.verts (P1OF.cpfL cs χ m),
                        (∃ c ∈ Φ, F74.coneOf ρ (Finset.image (FUSSRED.Cop.mk ν) A) = F74.coneOf ρ c) ↔
                          A ∈ P1OF.cpfL cs χ m) ∧
                    ((∀ (w : W), ∀ c ∈ Φ, ∃ c' ∈ Φ, ⇑(FUSSRAY.wL cs w) '' F74.coneOf ρ c = F74.coneOf ρ c') ∧
                        (∀ c ∈ Φ,
                            ∃ c' ∈ Φ,
                              ⇑(ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) '' F74.coneOf ρ c = F74.coneOf ρ c') ∧
                          ∀ c ∈ Φ, ∃ c' ∈ Φ, FUSSRAY.cj '' F74.coneOf ρ c = F74.coneOf ρ c') ∧
                      (Fintype.card B = 1 → (F1.facets Φ).card = 4 * m + 4) ∧
                        (Fintype.card B = 2 →
                          (F1.facets Φ).card = 2 * χ.order * (m * χ.order + 2) * (2 * m + χ.order))
```

Definitions of the project: [`FUSSRED.Cop.linearOrder`](VERIFY-DEFINITIONS.md#def-fussred-cop-linearorder), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY-DEFINITIONS.md#def-fussred-cop), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_4_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `Fintype.card B ≤ 2`, `1 ≤ m`.

The proof is in `Library/Steps/Join68.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-4-b"></a>
**Lean theorem** `ClusterFan.Theorem_9_4_b` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Theorem_9_4_b : FANGAPC.FANS
```

This is the same proposition as in `ClusterFan.Theorem_11_35_c`: [entry 1.18](VERIFY.md#entry-1-18).

```text
'ClusterFan.Theorem_9_4_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fangapc.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-4-c"></a>
**Lean theorem** `ClusterFan.Theorem_9_4_c` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Theorem_9_4_c : FANGAPC.UNIT_FANGAPC

def FANGAPC.UNIT_FANGAPC : Prop :=
FANGAPC.FANS ∧ FANGAPC.LENGTH ∧ FANGAPC.MOVE ∧ FANGAPC.SLICES ∧ FANGAPC.LABELSETS ∧ FANGAPC.KAPPA ∧ FANGAPC.LINKDET
```

Definitions of the project: [`FANGAPC.MOVE`](VERIFY-DEFINITIONS-2.md#def-fangapc-move), [`FANGAPC.SLICES`](VERIFY-DEFINITIONS-2.md#def-fangapc-slices), [`FANGAPC.KAPPA`](VERIFY-DEFINITIONS-2.md#def-fangapc-kappa), [`FANGAPC.LENGTH`](VERIFY-DEFINITIONS-2.md#def-fangapc-length), [`FANGAPC.LINKDET`](VERIFY-DEFINITIONS-2.md#def-fangapc-linkdet), [`FANGAPC.LABELSETS`](VERIFY-DEFINITIONS-2.md#def-fangapc-labelsets).

```text
'ClusterFan.Theorem_9_4_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapc.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 12.2

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-2). Status: formal proof.

<a id="thm-clusterfan-theorem-9-6-a"></a>
**Lean theorem** `ClusterFan.Theorem_9_6_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_6_a : VIII1STEP.UNIT_VIII1STEP
```

This is the same proposition as in `ClusterFan.Lemma_3_1`: [statement](#thm-clusterfan-lemma-3-1).

```text
'ClusterFan.Theorem_9_6_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Viii1step.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-6-b"></a>
**Lean theorem** `ClusterFan.Theorem_9_6_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_6_b : FTCOX.UNIT_FTCOX

def FTCOX.UNIT_FTCOX : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (l : List B),
          (∀ (i : B), i ∈ l) →
            l.Nodup →
              ∀ (ξ : B → ℤ),
                FTACY.HeightOf M l ξ →
                  ∀ (c γ : W) (w : ℤ × B → B →₀ ℝ),
                    c = (List.map cs.simple l).prod →
                      γ = χ.prod true * χ.prod false →
                        w = FTACY.wO cs c ξ ω →
                          ∃ (g : W) (δ : ℤ),
                            (δ = 0 ∨ δ = 1) ∧
                              c = g * γ * g⁻¹ ∧
                                ((∀ (x : ℤ × B), FTACY.PO ξ x ↔ FTACY.PB cs χ (x.1 + δ, x.2)) ∧
                                    ∀ (x : ℤ × B),
                                      FTACY.PO ξ x →
                                        w x =
                                            ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                              (FTACY.wB cs χ ω (x.1 + δ, x.2)) ∧
                                          FTACY.rt cs c w x =
                                            ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                              (FTACY.rt cs γ (FTACY.wB cs χ ω) (x.1 + δ, x.2))) ∧
                                  (∀ (x : ℤ × B),
                                      FTACY.PO ξ x →
                                        FTACY.PO ξ (FTCOX.sig cs χ.order x) ∧
                                          w (FTCOX.sig cs χ.order x) =
                                            -((F16.CoxeterSystem.geometricRepresentation cs) c) (w x)) ∧
                                    (∀ (x y : ℤ × B),
                                        FTACY.PO ξ x →
                                          FTACY.PO ξ y →
                                            (FTCOX.Cmp cs c w χ.order x y ↔
                                              FTCOX.Cmp cs γ (FTACY.wB cs χ ω) χ.order (x.1 + δ, x.2)
                                                (y.1 + δ, y.2))) ∧
                                      ((∀ (x : ℤ × B),
                                            FTACY.PO ξ x →
                                              ∃ (v : B →₀ ℝ) (m : ℤ), FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ x v m) ∧
                                          (∀ v ∈ F16.aPos cs,
                                              ∃ (x : ℤ × B), FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ x v 0) ∧
                                            ∀ (a : B → ℤ × B) (a' : B → B →₀ ℝ) (μ : B → ℤ),
                                              (∀ (i : B), FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ (a i) (a' i) (μ i)) →
                                                (FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ↔ FANCHAR.Lists χ a')) ∧
                                        (∀ (a b : B → ℤ × B) (a' b' : B → B →₀ ℝ) (μ ν : B → ℤ),
                                            (∀ (i : B), FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ (a i) (a' i) (μ i)) →
                                              (∀ (j : B), FTCOX.Lab cs χ c w (FTACY.PO ξ) g δ (b j) (b' j) (ν j)) →
                                                FANCHAR.Lists χ a' →
                                                  FANCHAR.Lists χ b' →
                                                    (∀ (i j : B) (m : ℤ),
                                                        (b j).1 - ↑χ.order ≤ (FTCOX.sg cs χ.order m (a i)).1 ∧
                                                            (FTCOX.sg cs χ.order m (a i)).1 ≤ (b j).1 + 1 ↔
                                                          m = FTCOX.kp χ.order a b i j) ∧
                                                      (∃! G : Matrix B B ℝ, FTCOX.IsWin cs c w χ.order a b G) ∧
                                                        ∀ (G : Matrix B B ℝ),
                                                          FTCOX.IsWin cs c w χ.order a b G →
                                                            (FANCHAR.IsWindow χ a' b' G ∧
                                                                (∀ (i j : B),
                                                                    FTCOX.Ew cs χ.order a b i j =
                                                                      FANCHAR.Eab χ a' b' i j) ∧
                                                                  FTCOX.Gx cs χ.order a b G = FTLAUR.Gz χ a' b' G) ∧
                                                              (Module.Finite ℝ ↥(FTCOX.seqx cs χ.order a b G) ∧
                                                                  (∃! U : Module.End ℝ ↥(FTCOX.seqx cs χ.order a b G),
                                                                      FTCOX.IsUpx cs χ.order a b G U) ∧
                                                                    (∃! D :
                                                                        Module.End ℝ ↥(FTCOX.seqx cs χ.order a b G),
                                                                        FTCOX.IsDnx cs χ.order a b G D) ∧
                                                                      ∀
                                                                        (U D :
                                                                          Module.End ℝ
                                                                            ↥(FTCOX.seqx cs χ.order a b G)),
                                                                        FTCOX.IsUpx cs χ.order a b G U →
                                                                          FTCOX.IsDnx cs χ.order a b G D →
                                                                            (∀
                                                                                (U' D' :
                                                                                  Module.End ℝ
                                                                                    ↥(FANCHAR.cutSeq χ a' b' G)),
                                                                                FANCHAR.IsUp χ a' b' G U' →
                                                                                  FANCHAR.IsDn χ a' b' G D' →
                                                                                    ∀ (m : ℝ),
                                                                                      LinearMap.det
                                                                                          (m • 1 - (U + D)) =
                                                                                        LinearMap.det
                                                                                          (m • 1 - (U' + D'))) ∧
                                                                              ∀ (m : ℝ),
                                                                                (Matrix.of fun (i j : B) ↦
                                                                                      Polynomial.eval m
                                                                                          (Polynomial.Chebyshev.S ℝ
                                                                                            (FTCOX.Ew cs χ.order a b i
                                                                                                j -
                                                                                              1)) *
                                                                                        G i j).det =
                                                                                  G.det *
                                                                                    LinearMap.det (m • 1 - (U + D))) ∧
                                                                (G.det ≠ 0 ∧
                                                                    ∀ (θ : ℝ),
                                                                      0 < θ →
                                                                        θ < Real.pi / (↑χ.order + 1) →
                                                                          (Matrix.of fun (i j : B) ↦
                                                                                  Real.sin
                                                                                      (θ *
                                                                                        ↑(FTCOX.Ew cs χ.order a b i
                                                                                            j)) *
                                                                                    G i j).det ≠
                                                                              0 ∧
                                                                            SignType.sign
                                                                                (Matrix.of fun (i j : B) ↦
                                                                                    Real.sin
                                                                                        (θ *
                                                                                          ↑(FTCOX.Ew cs χ.order a b i
                                                                                              j)) *
                                                                                      G i j).det =
                                                                              SignType.sign G.det) ∧
                                                                  ∀ (s : ℤ),
                                                                    (∃! r : W, FTCOX.IsTr cs c w χ.order a b G s r) ∧
                                                                      ∀ (r : W),
                                                                        FTCUT.IsTrans χ a' b' (s + δ) r →
                                                                          FTCOX.IsTr cs c w χ.order a b G s
                                                                            (g * r * g⁻¹)) ∧
                                          (∃ (a : B → ℤ × B) (b : B → ℤ × B) (G : Matrix B B ℝ),
                                              FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ∧
                                                FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order b ∧
                                                  FTCOX.IsWin cs c w χ.order a b G ∧
                                                    (Matrix.of fun (i j : B) ↦
                                                          Real.sin
                                                              (Real.pi / (↑χ.order + 1) *
                                                                ↑(FTCOX.Ew cs χ.order a b i j)) *
                                                            G i j).det =
                                                      0) ∧
                                            (∀ (C D : Finset (ℤ × B)) (u u' : W),
                                                (∀ x ∈ C, FTACY.PO ξ x) →
                                                  (∀ y ∈ D, FTACY.PO ξ y) →
                                                    FTACY.coneCD cs w χ.order C u D u' =
                                                      FTCOX.zwm cs χ.order (-δ) 1
                                                        (FTACY.coneCD cs (FTACY.wB cs χ ω) χ.order
                                                          (Finset.image (fun (x : ℤ × B) ↦ (x.1 + δ, x.2)) C) (u * g)
                                                          (Finset.image (fun (x : ℤ × B) ↦ (x.1 + δ, x.2)) D)
                                                          (u' * g))) ∧
                                              ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                                                F74.IsDecoration cs χ k →
                                                  ∀ (s : ℤ),
                                                    (∀ (s' : ℤ),
                                                        FTACY.FanW cs c w (FTACY.PO ξ) χ.order s =
                                                          FTCOX.zwm cs χ.order (-δ) g ''
                                                            FTACY.FanW cs γ (FTACY.wB cs χ ω) (FTACY.PB cs χ) χ.order
                                                              s') ∧
                                                      FTACY.FanW cs c w (FTACY.PO ξ) χ.order s =
                                                          {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
                                                            ∃ f ∈ F1.facets (F74.Xi cs χ ω k),
                                                              K = HXT28.coneOf (F74.xiRay χ k) f} ∧
                                                        (∀ (m : ℤ) (u : W),
                                                            FTCOX.zwm cs χ.order m u ''
                                                                FTACY.FanW cs c w (FTACY.PO ξ) χ.order s =
                                                              FTACY.FanW cs c w (FTACY.PO ξ) χ.order s) ∧
                                                          ⋃₀ FTACY.FanW cs c w (FTACY.PO ξ) χ.order s = Set.univ ∧
                                                            F74.IsCompleteFan ⊤ (F74.xiRay χ k) (F74.Xi cs χ ω k) ∧
                                                              ∀ f ∈ F1.facets (F74.Xi cs χ ω k),
                                                                f.card = 2 * Fintype.card B
```

Definitions of the project: [`FTCOX.zwm`](VERIFY-DEFINITIONS-2.md#def-ftcox-zwm), [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`FTCOX.seqx`](VERIFY-DEFINITIONS-2.md#def-ftcox-seqx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FTCOX.Cmp`](VERIFY-DEFINITIONS-2.md#def-ftcox-cmp), [`FTACY.HeightOf`](VERIFY-DEFINITIONS-2.md#def-ftacy-heightof), [`FTACY.PB`](VERIFY-DEFINITIONS-2.md#def-ftacy-pb), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FTCOX.IsWin`](VERIFY-DEFINITIONS-2.md#def-ftcox-iswin), [`HXT28.coneOf`](VERIFY-DEFINITIONS-4.md#def-hxt28-coneof), [`FTCOX.Gx`](VERIFY-DEFINITIONS-2.md#def-ftcox-gx), [`FTCOX.IsUpx`](VERIFY-DEFINITIONS-2.md#def-ftcox-isupx), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FTCOX.kp`](VERIFY-DEFINITIONS-2.md#def-ftcox-kp), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`FTACY.rt`](VERIFY-DEFINITIONS-2.md#def-ftacy-rt), [`FTCOX.Ew`](VERIFY-DEFINITIONS-2.md#def-ftcox-ew), [`FTACY.wO`](VERIFY-DEFINITIONS-2.md#def-ftacy-wo), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FTCOX.IsLst`](VERIFY-DEFINITIONS-2.md#def-ftcox-islst), [`FTCOX.IsTr`](VERIFY-DEFINITIONS-2.md#def-ftcox-istr), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`FTCUT.IsTrans`](VERIFY-DEFINITIONS-2.md#def-ftcut-istrans), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FTCOX.sig`](VERIFY-DEFINITIONS-2.md#def-ftcox-sig), [`FTCOX.Lab`](VERIFY-DEFINITIONS-2.md#def-ftcox-lab), [`FTACY.coneCD`](VERIFY-DEFINITIONS-2.md#def-ftacy-conecd), [`FTACY.wB`](VERIFY-DEFINITIONS-2.md#def-ftacy-wb), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FTACY.PO`](VERIFY-DEFINITIONS-2.md#def-ftacy-po), [`FTCOX.IsDnx`](VERIFY-DEFINITIONS-2.md#def-ftcox-isdnx), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`FTACY.FanW`](VERIFY-DEFINITIONS-2.md#def-ftacy-fanw), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg), [`FTLAUR.Gz`](VERIFY-DEFINITIONS-2.md#def-ftlaur-gz), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Theorem_9_6_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), i ∈ l`, `l.Nodup`, `FTACY.HeightOf M l ξ`, `c = (List.map cs.simple l).prod`, `γ = χ.prod true * χ.prod false`, `w = FTACY.wO cs c ξ ω`.

The proof is in `Library/Steps/Ftcox.lean`, with a hand proof and a fidelity statement in the comments.

## Theorem 12.3

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-3). Status: formal proof.

<a id="thm-clusterfan-theorem-9-12-a"></a>
**Lean theorem** `ClusterFan.Theorem_9_12_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_12_a : MOORDERS.UNIT_MOORDERS

def MOORDERS.UNIT_MOORDERS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (x x' : ℤ × B),
              FANPLACE.Pl χ x →
                FANPLACE.Pl χ x' →
                  2 ≤ x'.1 - x.1 →
                    x'.1 - x.1 ≤ ↑χ.order →
                      FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω x') = -1 →
                        (∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                            FANPLACE.Fam χ ω x.1 Z ∧
                              (∀ z ∈ Z, 0 < e z) ∧
                                FANPLACE.dd χ x + FANPLACE.dd χ x' = ∑ z ∈ Z, e z • FANPLACE.dd χ z ∧
                                  ∀ z ∈ Z,
                                    x.1 < z.1 ∧
                                      z.1 < x'.1 ∧
                                        FANPLACE.ip M (FANPLACE.dd χ z) (FANPLACE.ll χ ω x') = 0 ∧
                                          FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω z) = 0) ∧
                          MOORDERS.DividesSome χ (Polynomial.Chebyshev.S ℝ (x'.1 - x.1)) ∧
                            MOORDERS.DividesSome χ (Polynomial.Chebyshev.S ℝ (↑χ.order - (x'.1 - x.1)))) ∧
        (∀ (a a' : B → B →₀ ℝ),
            FANCHAR.Lists χ a →
              FANCHAR.Lists χ a' →
                ∀ (P : Polynomial ℝ),
                  MOPOLY.MoPoly χ a a' P →
                    (∀ (k : ℕ), Polynomial.Chebyshev.S ℝ (↑k - 1) ∣ P → k ≤ χ.order + 1) ∧
                      (∀ (q : ℕ), 3 ≤ q → MOORDERS.Psi q ∣ P → MOORDERS.InRange χ.order q) ∧
                        ∀ (G : Matrix B B ℝ),
                          FANCHAR.IsWindow χ a a' G →
                            ∀ (s : Equiv.Perm B),
                              (∀ (s' : Equiv.Perm B), (∀ (j : B), G (s' j) j ≠ 0) ↔ s' = s) →
                                P = ∏ j : B, Polynomial.Chebyshev.S ℝ (FANCHAR.Eab χ a a' (s j) j - 1)) ∧
          (P6V.IsCryst M →
              ∀ (a a' : B → B →₀ ℝ),
                FANCHAR.Lists χ a →
                  FANCHAR.Lists χ a' →
                    ∀ (P : Polynomial ℝ),
                      MOPOLY.MoPoly χ a a' P →
                        (∃ (Q : Polynomial ℤ), Q.Monic ∧ Polynomial.map (Int.castRingHom ℝ) Q = P) ∧
                          ((∀ (z : ℂ), (Polynomial.map (algebraMap ℝ ℂ) P).IsRoot z → z.im = 0) ↔
                            P ∈
                              Submonoid.closure
                                {Q : Polynomial ℝ |
                                  ∃ (q : ℕ), (3 ≤ q ∧ MOORDERS.InRange χ.order q) ∧ Q = MOORDERS.Psi q})) ∧
            (P6V.IsCryst M →
              (∃ (i : B) (j : B), M.M i j = 3) →
                (∀ (k : ℕ), 1 ≤ k → (MOORDERS.DividesSome χ (Polynomial.Chebyshev.S ℝ (↑k - 1)) ↔ k ≤ χ.order + 1)) ∧
                  (∀ (q : ℕ), 3 ≤ q → (MOORDERS.DividesSome χ (MOORDERS.Psi q) ↔ MOORDERS.InRange χ.order q)) ∧
                    ∀ (q p : ℕ),
                      3 ≤ q →
                        p.Coprime q →
                          ((∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (P : Polynomial ℝ),
                              FANCHAR.Lists χ a ∧
                                FANCHAR.Lists χ a' ∧
                                  MOPOLY.MoPoly χ a a' P ∧
                                    Polynomial.eval (2 * Real.cos (2 * Real.pi * ↑p / ↑q)) P = 0) ↔
                            MOORDERS.InRange χ.order q))
```

Definitions of the project: [`MOORDERS.DividesSome`](VERIFY-DEFINITIONS-3.md#def-moorders-dividessome), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`MOORDERS.Psi`](VERIFY-DEFINITIONS-3.md#def-moorders-psi), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`MOORDERS.InRange`](VERIFY-DEFINITIONS-3.md#def-moorders-inrange), [`MOPOLY.MoPoly`](VERIFY-DEFINITIONS-3.md#def-mopoly-mopoly), [`P6V.IsCryst`](VERIFY-DEFINITIONS-3.md#def-p6v-iscryst), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Theorem_9_12_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Moorders.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-theorem-9-12-b"></a>
**Lean theorem** `ClusterFan.Theorem_9_12_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Theorem_9_12_b : MOALLPAIRS.UNIT_MOALLPAIRS

def MOALLPAIRS.UNIT_MOALLPAIRS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      MOALLPAIRS.StP1 cs χ ∧
        MOALLPAIRS.StE cs χ ∧ MOALLPAIRS.StA cs χ ∧ MOALLPAIRS.StB cs χ ∧ MOALLPAIRS.StC cs χ ∧ MOALLPAIRS.StD cs χ
```

Definitions of the project: [`MOALLPAIRS.StA`](VERIFY-DEFINITIONS-3.md#def-moallpairs-sta), [`MOALLPAIRS.StE`](VERIFY-DEFINITIONS-3.md#def-moallpairs-ste), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`MOALLPAIRS.StP1`](VERIFY-DEFINITIONS-3.md#def-moallpairs-stp1), [`MOALLPAIRS.StD`](VERIFY-DEFINITIONS-3.md#def-moallpairs-std), [`MOALLPAIRS.StB`](VERIFY-DEFINITIONS-3.md#def-moallpairs-stb), [`MOALLPAIRS.StC`](VERIFY-DEFINITIONS-3.md#def-moallpairs-stc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

```text
'ClusterFan.Theorem_9_12_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Moallpairs.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 12.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-4). Status: formal proof.

<a id="thm-clusterfan-lemma-9-13"></a>
**Lean theorem** `ClusterFan.Lemma_9_13` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_13 : MOORDERS.UNIT_MOORDERS
```

This is the same proposition as in `ClusterFan.Theorem_9_12_a`: [statement](#thm-clusterfan-theorem-9-12-a).

```text
'ClusterFan.Lemma_9_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Moorders.lean`, with a hand proof and a fidelity statement in the comments.

## Corollary 12.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-5). Status: formal proof.

<a id="thm-clusterfan-corollary-9-14"></a>
**Lean theorem** `ClusterFan.Corollary_9_14` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Corollary_9_14 : SEC9X.C914

def SEC9X.C914 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s y : ℤ × B) (g : ℤ),
          FANPLACE.Pl χ s →
            FANPLACE.Pl χ y →
              FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω s) = 1 →
                g = y.1 - s.1 →
                  0 ≤ g →
                    g ≤ ↑χ.order - 2 →
                      MOORDERS.DividesSome χ (Polynomial.Chebyshev.S ℝ (g + 1 - 1)) ∧
                        MOORDERS.DividesSome χ (Polynomial.Chebyshev.S ℝ (g + 3 - 1))
```

Definitions of the project: [`MOORDERS.DividesSome`](VERIFY-DEFINITIONS-3.md#def-moorders-dividessome), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Corollary_9_14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANPLACE.Pl χ s`, `FANPLACE.Pl χ y`, `FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω s) = 1`, `g = y.1 - s.1`, `0 ≤ g`, `g ≤ ↑χ.order - 2`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 12.6

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-6). Status: formal proof.

<a id="thm-clusterfan-lemma-9-15"></a>
**Lean theorem** `ClusterFan.Lemma_9_15` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_15 : SEC9X.L915

def SEC9X.L915 : Prop :=
∀ (B W : Type) [Fintype B] [inst : DecidableEq B] (M : CoxeterMatrix B) [inst_1 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    P6V.IsCryst M →
      ∀ (r : ℕ) (N : Set B),
        SEC9X.IsParts M r N →
          ∀ e₀ ∈ N,
            ∀ e₁ ∈ N,
              M.M e₀ e₁ = 3 →
                ∀ (R : Set (B →₀ ℝ)),
                  R =
                      {x : B →₀ ℝ |
                        ∃ (w : W),
                          ∃ i ∈ N, x = ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i)} →
                    (∀ β ∈ R, (∀ i ∈ N, ∃ (m : ℤ), β i = ↑m) ∧ ∃ i ∈ N, β i ≠ 0) ∧
                      ∃ e ∈ N, ∃ ϑ ∈ R, ∀ β ∈ R, (∀ (i : B), 0 ≤ β i) → β ≠ ϑ → β e = 0 ∨ β e = 1
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`SEC9X.IsParts`](VERIFY-DEFINITIONS-3.md#def-sec9x-isparts), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`P6V.IsCryst`](VERIFY-DEFINITIONS-3.md#def-p6v-iscryst), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

```text
'ClusterFan.Lemma_9_15' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `P6V.IsCryst M`, `SEC9X.IsParts M r N`, `e₀ ∈ N`, `e₁ ∈ N`, `M.M e₀ e₁ = 3`, `R = {x : B →₀ ℝ | ∃ (w : W), ∃ i ∈ N, x = ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i)}`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

## Lemma 12.7

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-12-7). Status: formal proof.

<a id="thm-clusterfan-lemma-9-16"></a>
**Lean theorem** `ClusterFan.Lemma_9_16` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Lemma_9_16 : SEC9X.L916

def SEC9X.L916 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    P6V.IsCryst M →
      (∃ (i : B) (j : B), M.M i j = 3) →
        ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
          F74.IsFundamentalWeights M ω →
            ∀ (k : ℤ),
              3 ≤ k →
                k ≤ ↑χ.order - 1 →
                  ∃ (s : ℤ × B) (y : ℤ × B),
                    FANPLACE.Pl χ s ∧
                      FANPLACE.Pl χ y ∧
                        (y.1 - s.1 = k - 1 ∨ y.1 - s.1 = k - 3) ∧
                          FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω s) = 1
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`P6V.IsCryst`](VERIFY-DEFINITIONS-3.md#def-p6v-iscryst), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Lemma_9_16' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `P6V.IsCryst M`, `∃ (i : B) (j : B), M.M i j = 3`, `F74.IsFundamentalWeights M ω`, `3 ≤ k`, `k ≤ ↑χ.order - 1`.

The proof is in `Library/Steps/Sec9x.lean`, with a hand proof and a fidelity statement in the comments.

## Example 13.1 (rank one)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-13-1). Status: formal proof.

<a id="thm-clusterfan-example-8-1-a"></a>
**Lean theorem** `ClusterFan.Example_8_1_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_1_a : FANEX.RANK1

def FANEX.RANK1 : Prop :=
∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (ω : Fin 1 → Fin 1 →₀ ℝ),
  F74.IsFundamentalWeights M ω →
    ∀ (k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      F74.IsDecoration cs χ k →
        (Nat.card W = 2 ∧
            χ.order = 2 ∧
              (F16.aPos cs).card = 2 ∧ ∀ (C : Finset (Fin 1 →₀ ℝ)), F74.IsCluster χ C ↔ ∃ a ∈ F16.aPos cs, C = {a}) ∧
          (F1.faces (F74.Xi cs χ ω k) 0).card = 8 ∧ (F1.faces (F74.Xi cs χ ω k) 1).card = 8
```

Definitions of the project: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanex.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-1-b"></a>
**Lean theorem** `ClusterFan.Example_8_1_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_1_b : FANEXB.TYPEA1

def FANEXB.TYPEA1 : Prop :=
∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (ω : Fin 1 → Fin 1 →₀ ℝ),
  F74.IsFundamentalWeights M ω →
    ∀ (k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      F74.IsDecoration cs χ k →
        {K : Set ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) |
              ∃ f ∈ F1.facets (F74.Xi cs χ ω k), K = F74.coneOf (F74.xiRay χ k) f} =
            {K : Set ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) | ∃ (j : ℤ), 0 ≤ j ∧ j < 8 ∧ K = FANEXB.sec χ (ω 0) j} ∧
          (∀ (a a' : Fin 1 → Fin 1 →₀ ℝ) (G : Matrix (Fin 1) (Fin 1) ℝ),
              FANCHAR.Lists χ a →
                FANCHAR.Lists χ a' →
                  FANCHAR.IsWindow χ a a' G →
                    (a = a' → G 0 0 = 1 ∧ FANCHAR.Eab χ a a' 0 0 = 1) ∧
                      (a ≠ a' → G 0 0 = -1 ∧ FANCHAR.Eab χ a a' 0 0 = 3) ∧
                        ∀ (r : W),
                          FANTWO.IsTrans χ a a' G 0 r →
                            ∀ (g : W) (u v : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)),
                              u =
                                  F74.xiRay χ k
                                    { half := false,
                                      vtx :=
                                        { root := a 0,
                                          pt :=
                                            ((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.xv χ (a 0)) } } →
                                v =
                                    F74.xiRay χ k
                                      { half := true,
                                        vtx :=
                                          { root := a' 0,
                                            pt :=
                                              ((F16.CoxeterSystem.geometricRepresentation cs) (g * r))
                                                (F16.xv χ (a' 0)) } } →
                                  (a = a' → v = FANREAL.zpw χ 1 u) ∧ (a ≠ a' → v = FANREAL.zpw χ (-1) u)) ∧
            (χ.colour 0 = false →
              HXT41.levIdx χ (-F16.simpleRoot 0) = 0 ∧
                HXT41.levIdx χ (F16.simpleRoot 0) = 2 ∧
                  {z : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ) |
                        ∃ v ∈ F16.verts (F16.cpf cs χ), z = F74.xiRay χ k { half := false, vtx := v }} =
                      {z : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ) |
                        ∃ (j : ℤ), 0 ≤ j ∧ j < 4 ∧ z = FANREAL.zpw χ (2 * j) ((1 / 2) • ω 0, 0)} ∧
                    {z : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ) |
                        ∃ v ∈ F16.verts (F16.cpf cs χ), z = F74.xiRay χ k { half := true, vtx := v }} =
                      {z : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ) |
                        ∃ (j : ℤ), 0 ≤ j ∧ j < 4 ∧ z = FANREAL.zpw χ (2 * j + 1) ((1 / 2) • ω 0, 0)})
```

Definitions of the project: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`FANTWO.IsTrans`](VERIFY-DEFINITIONS-2.md#def-fantwo-istrans), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.coneOf`](VERIFY-DEFINITIONS.md#def-f74-coneof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANEXB.sec`](VERIFY-DEFINITIONS-2.md#def-fanexb-sec), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_1_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanexb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-1-c"></a>
**Lean theorem** `ClusterFan.Example_8_1_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_1_c : FANDET.UNIT_FANDET
```

This is the same proposition as in `ClusterFan.Theorem_A`: [entry 1.6](VERIFY.md#entry-1-6).

```text
'ClusterFan.Example_8_1_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fandet.lean`, with a hand proof and a fidelity statement in the comments.

## Example 13.2 (rank two)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-13-2). Status: formal proof.

<a id="thm-clusterfan-example-8-2-a"></a>
**Lean theorem** `ClusterFan.Example_8_2_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_2_a : FANEX.RANK2

def FANEX.RANK2 : Prop :=
∀ (m : ℕ),
  3 ≤ m →
    ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
      (χ : F16.Bicolouring cs) (ω : Fin 2 → Fin 2 →₀ ℝ),
      F74.IsFundamentalWeights (CoxeterMatrix.I (m - 2)) ω →
        ∀ (k : (Fin 2 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (Nat.card W = 2 * m ∧
                χ.order = m ∧
                  (F16.aPos cs).card = m + 2 ∧
                    ∀ (i : Fin 2),
                      {y : Fin 2 →₀ ℝ |
                            ∃ (g : W), y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (ω i)}.ncard =
                        m) ∧
              ((F1.faces (F16.cpf cs χ) 0).card = m * (m + 2) ∧ (F1.faces (F16.cpf cs χ) 1).card = 2 * m * (m + 2)) ∧
                (F1.faces (F74.Xi cs χ ω k) 0).card = 2 * m * (m + 2) ∧
                  (F1.faces (F74.Xi cs χ ω k) 1).card = 2 * m * (m + 2) * (m + 3) ∧
                    (F1.faces (F74.Xi cs χ ω k) 2).card = 4 * m * (m + 2) ^ 2 ∧
                      (F1.faces (F74.Xi cs χ ω k) 3).card = 2 * m * (m + 2) ^ 2
```

Definitions of the project: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `3 ≤ m`, `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.I (m - 2)) ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanex.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-2-b"></a>
**Lean theorem** `ClusterFan.Example_8_2_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_2_b : L90SPH.UPSTAIRS

def L90SPH.UPSTAIRS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k → Nonempty (↑(P5C511S.Realization (F74.Xi cs χ ω k)) ≃ₜ ↑(Metric.sphere 0 1))
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_2_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/L90sph.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-2-c"></a>
**Lean theorem** `ClusterFan.Example_8_2_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_2_c : FANEX.TYPEA2

def FANEX.TYPEA2 : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : F16.Bicolouring cs)
  (ω : Fin 2 → Fin 2 →₀ ℝ),
  F74.IsFundamentalWeights (CoxeterMatrix.I 1) ω →
    ∀ (k : (Fin 2 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      F74.IsDecoration cs χ k →
        (F1.faces (F74.Xi cs χ ω k) 0).card = 30 ∧
          (F1.faces (F74.Xi cs χ ω k) 1).card = 180 ∧
            (F1.faces (F74.Xi cs χ ω k) 2).card = 300 ∧ (F1.faces (F74.Xi cs χ ω k) 3).card = 150
```

Definitions of the project: [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_2_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F74.IsFundamentalWeights (CoxeterMatrix.I 1) ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanex.lean`, with a hand proof and a fidelity statement in the comments.

## Example 13.3 (type $A_2$)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-13-3). Status: formal proof.

<a id="thm-clusterfan-example-8-3"></a>
**Lean theorem** `ClusterFan.Example_8_3` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_3 : FANEXB.TYPEA2B

def FANEXB.TYPEA2B : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : F16.Bicolouring cs),
  χ.colour 0 = false →
    χ.colour 1 = true →
      ∀ (ω : Fin 2 → Fin 2 →₀ ℝ),
        F74.IsFundamentalWeights (CoxeterMatrix.I 1) ω →
          ∀ (k : (Fin 2 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
            F74.IsDecoration cs χ k →
              (χ.order = 3 ∧
                  Function.Injective FANEXB.lab ∧
                    F16.aPos cs = Finset.image FANEXB.lab Finset.univ ∧
                      ∀ (t : Fin 5),
                        HXT41.levIdx χ (FANEXB.lab t) = ↑t ∧
                          ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANEXB.lab t) =
                              FANEXB.dcol t ∧
                            ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                  (F16.xv χ (FANEXB.lab t)) =
                                FANEXB.lcol (fun (i : Fin 2) ↦ (1 / 2) • ω i) t ∧
                              (∀ (y : Fin 2 →₀ ℝ),
                                  { root := FANEXB.lab t, pt := y } ∈ F16.verts (F16.cpf cs χ) ↔
                                    ∃ (g : W),
                                      y =
                                        ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                          ((1 / 2) • ω (FANEXB.node t))) ∧
                                ∀ (y : Fin 2 →₀ ℝ),
                                  { root := FANEXB.lab t, pt := y } ∈ F16.verts (F16.cpf cs χ) →
                                    F74.xiRay χ k { half := false, vtx := { root := FANEXB.lab t, pt := y } } =
                                        FANREAL.zpw χ ↑↑t (y, 0) ∧
                                      F74.xiRay χ k { half := true, vtx := { root := FANEXB.lab t, pt := y } } =
                                        FANREAL.zpw χ (↑↑t + 1) (y, 0)) ∧
                ∃ (a : Fin 2 → Fin 2 →₀ ℝ) (a' : Fin 2 → Fin 2 →₀ ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ),
                  a = ![-F16.simpleRoot 0, F16.simpleRoot 1] ∧
                    a' = ![F16.simpleRoot 0 + F16.simpleRoot 1, F16.simpleRoot 0] ∧
                      G = !![-1, -1; 1, 0] ∧
                        FANCHAR.Lists χ a ∧
                          FANCHAR.Lists χ a' ∧
                            FANCHAR.IsWindow χ a a' G ∧
                              G.det = 1 ∧
                                (∀ (θ : ℝ),
                                    (Matrix.of fun (i j : Fin 2) ↦ Real.sin (θ * ↑(FANCHAR.Eab χ a a' i j)) * G i j) =
                                        !![-Real.sin (3 * θ), -Real.sin (4 * θ); Real.sin (2 * θ), 0] ∧
                                      (Matrix.of fun (i j : Fin 2) ↦
                                            Real.sin (θ * ↑(FANCHAR.Eab χ a a' i j)) * G i j).det =
                                        Real.sin (2 * θ) * Real.sin (4 * θ)) ∧
                                  (∀ (θ : ℝ), 0 < θ → θ < Real.pi / 4 → 0 < Real.sin (2 * θ) * Real.sin (4 * θ)) ∧
                                    Real.sin (2 * (Real.pi / 4)) * Real.sin (4 * (Real.pi / 4)) = 0 ∧
                                      (∀ (U D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
                                          FANCHAR.IsUp χ a a' G U →
                                            FANCHAR.IsDn χ a a' G D →
                                              ∀ (m : ℝ), LinearMap.det (m • 1 - (U + D)) = m ^ 2 * (m ^ 2 - 2)) ∧
                                        (∀ (m : ℝ), m ^ 2 * (m ^ 2 - 2) = 0 → m ≤ √2) ∧
                                          √2 ^ 2 * (√2 ^ 2 - 2) = 0 ∧ √2 = 2 * Real.cos (Real.pi / 4)
```

Definitions of the project: [`FANEXB.dcol`](VERIFY-DEFINITIONS-2.md#def-fanexb-dcol), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FANEXB.node`](VERIFY-DEFINITIONS-2.md#def-fanexb-node), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANEXB.lab`](VERIFY-DEFINITIONS-2.md#def-fanexb-lab), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANEXB.lcol`](VERIFY-DEFINITIONS-2.md#def-fanexb-lcol), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Example_8_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `χ.colour 0 = false`, `χ.colour 1 = true`, `F74.IsFundamentalWeights (CoxeterMatrix.I 1) ω`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanexb.lean`, with a hand proof and a fidelity statement in the comments.

## Question 13.4

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-13-4). Status: question of the paper, no claim.

Note: a question, no claim; the theorems are the known facts that its text states.

<a id="thm-clusterfan-question-8-8-a"></a>
**Lean theorem** `ClusterFan.Question_8_8_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_a : FCJOINE.REALSH

def FCJOINE.REALSH : Prop :=
∀ (Q : F18.CoxFactor) (j : ℤ) (w : Q.G),
  FANGAPB.PosetIso (F16.cpf Q.cs Q.chi) {FANGAPB.rowZ Q.chi (j, w)} (FANGAPB.KZ Q (j, w)) ∧
    ((Complex.exp (2 * ↑Real.pi * Complex.I * ↑j / (↑Q.chi.order + 2))).im = 0 → SHL.Shellable (FANGAPB.KZ Q (j, w)))
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANGAPB.PosetIso`](VERIFY-DEFINITIONS.md#def-fangapb-posetiso), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_8_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-b"></a>
**Lean theorem** `ClusterFan.Question_8_8_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_b : REM8.REALROOT

def REM8.REALROOT : Prop :=
∀ (L : ℕ) (j : ℤ),
  1 ≤ L →
    ((Complex.exp (2 * ↑Real.pi * Complex.I * ↑j / ↑L)).im = 0 ↔ ↑L ∣ 2 * j) ∧
      (0 ≤ j → j < ↑L → (↑L ∣ 2 * j ↔ j = 0 ∨ 2 * j = ↑L))
```


```text
'ClusterFan.Question_8_8_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `1 ≤ L`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-c"></a>
**Lean theorem** `ClusterFan.Question_8_8_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_c : REM8.FACES

def REM8.FACES : Prop :=
∀ (Q : F18.CoxFactor),
  (∀ s ∈ F16.cpf Q.cs Q.chi, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v') ∧
    (∀ (w : Q.G),
        ∀ s ∈ F16.cpf Q.cs Q.chi,
          Finset.image (F16.act Q.cs w) s = s ↔
            ∀ v ∈ s, v.pt ∈ ((F16.CoxeterSystem.geometricRepresentation Q.cs) w - 1).ker) ∧
      ∀ (Y : Submodule ℝ (Q.B →₀ ℝ)) (w : Q.G),
        (∀ y ∈ Y, ((F16.CoxeterSystem.geometricRepresentation Q.cs) w) y ∈ Y) →
          ∀ F ∈ REM8.RSgrp Q,
            ∀ s ∈ F16.cpf Q.cs Q.chi,
              (∀ v ∈ s, v.pt ∈ Y) →
                Finset.image (fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) s ∈ F16.cpf Q.cs Q.chi ∧
                  ∀ v ∈ Finset.image (fun (v : F16.CPFVtx Q.B) ↦ F (F16.act Q.cs w v)) s, v.pt ∈ Y
```

Definitions of the project: [`REM8.RSgrp`](VERIFY-DEFINITIONS-3.md#def-rem8-rsgrp), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

```text
'ClusterFan.Question_8_8_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-d"></a>
**Lean theorem** `ClusterFan.Question_8_8_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_d : REM8.FLATW

def REM8.FLATW : Prop :=
∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [inst : Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
  ↑((F16.CoxeterSystem.geometricRepresentation cs) w - 1).ker =
      {x : B →₀ ℝ |
        ∀ (t : W),
          (∃ (r : B →₀ ℝ), F9.IsPosRootOf cs t r) →
            (∀ y ∈ ((F16.CoxeterSystem.geometricRepresentation cs) w - 1).ker,
                ((F16.CoxeterSystem.geometricRepresentation cs) t) y = y) →
              ((F16.CoxeterSystem.geometricRepresentation cs) t) x = x} ∧
    ∃ A ⊆ F16.roots cs,
      ↑((F16.CoxeterSystem.geometricRepresentation cs) w - 1).ker =
        {x : B →₀ ℝ | ∀ r ∈ A, ((F16.CoxeterMatrix.geometricForm M) r) x = 0}
```

Definitions of the project: [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F9.IsPosRootOf`](VERIFY-DEFINITIONS-2.md#def-f9-isposrootof).

```text
'ClusterFan.Question_8_8_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-e"></a>
**Lean theorem** `ClusterFan.Question_8_8_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_e : REM8.HALFTURN

def REM8.HALFTURN : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (z : W),
      (∀ (x : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) z) x = -x) →
        Even χ.order ∧
          ∀ s ∈ F16.cpf cs χ,
            ∀ v ∈ s,
              (F16.Rx χ)^[(χ.order + 2) / 2] v = F16.act cs z v ∧ F16.act cs z v = { root := v.root, pt := -v.pt }
```

Definitions of the project: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_8_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `∀ (x : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) z) x = -x`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-f"></a>
**Lean theorem** `ClusterFan.Question_8_8_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_f : FCJOINE.SMALLS

def FCJOINE.SMALLS : Prop :=
∀ (Q : F18.CoxFactor) (j : ℤ) (w : Q.G),
  Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w)) ≤ 2 →
    F1.dim (FANGAPB.KZ Q (j, w)) ≤ 1 ∧ SHL.Shellable (FANGAPB.KZ Q (j, w))
```

Definitions of the project: [`FANGAPB.Eig`](VERIFY-DEFINITIONS.md#def-fangapb-eig), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz).

```text
'ClusterFan.Question_8_8_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Module.finrank ℂ ↥(FANGAPB.Eig Q.chi (j, w)) ≤ 2`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-g"></a>
**Lean theorem** `ClusterFan.Question_8_8_g` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_g : REM1.GRAPHCM

def REM1.GRAPHCM : Prop :=
∀ (V : Type) [inst : LinearOrder V] (K : Finset (Finset V)),
  F1.IsComplex K →
    (∀ s ∈ K, s.card ≤ 2) →
      (F1.IsCM K ∧ F1.dim K = 1 ↔ (P1CONN.gr K ∅).Connected ∧ ∃ s ∈ K, s.card = 2) ∧
        (F1.dim K = 1 →
          ∀ k < {v : V | {v} ∈ K}.ncard, P1CONN.IsKCM k K ↔ ∀ (S : Finset V), S.card < k → (P1CONN.gr K S).Connected)
```

Definitions of the project: [`P1CONN.gr`](VERIFY-DEFINITIONS-3.md#def-p1conn-gr), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`P1CONN.IsKCM`](VERIFY-DEFINITIONS-3.md#def-p1conn-iskcm).

```text
'ClusterFan.Question_8_8_g' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F1.IsComplex K`, `∀ s ∈ K, s.card ≤ 2`.

The proof is in `Library/Steps/Rem1.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-h"></a>
**Lean theorem** `ClusterFan.Question_8_8_h` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_h : UniA.CMTWO

def UniA.CMTWO : Prop :=
∀ (V : Type) [inst : LinearOrder V] (K : Finset (Finset V)), F1.IsCM K → (∀ s ∈ K, s.card ≤ 2) → SHL.Shellable K
```

Definitions of the project: [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable).

```text
'ClusterFan.Question_8_8_h' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `F1.IsCM K`, `∀ s ∈ K, s.card ≤ 2`.

The proof is in `Library/Steps/Rowdim4.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-i"></a>
**Lean theorem** `ClusterFan.Question_8_8_i` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_i : JOIN3B.T913

def JOIN3B.T913 : Prop :=
∀ (Q : F18.CoxFactor) (w : Q.G),
  (JOIN3B.Pure (F16.orbitC (JOIN3B.CPF Q.chi) (F16.act Q.cs w)) ∧
      SHL.Shellable (F16.orbitC (JOIN3B.CPF Q.chi) (F16.act Q.cs w)) ∧
        F1.dim (F16.orbitC (JOIN3B.CPF Q.chi) (F16.act Q.cs w)) = ↑(JOIN3B.dFix Q w) - 1) ∧
    (Even Q.chi.order →
        JOIN3B.Pure (JOIN3B.Rrow Q ((Q.chi.order + 2) / 2) w) ∧
          SHL.Shellable (JOIN3B.Rrow Q ((Q.chi.order + 2) / 2) w) ∧
            F1.IsCM (JOIN3B.Rrow Q ((Q.chi.order + 2) / 2) w) ∧
              F1.dim (JOIN3B.Rrow Q ((Q.chi.order + 2) / 2) w) = ↑(JOIN3B.dFixN Q w) - 1) ∧
      (∀ (k : ℕ),
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑Q.chi.order + 2))).im = 0 →
            SHL.Shellable (JOIN3B.Rrow Q k w)) ∧
        ∀ (m n : ℕ),
          (∃ (T : F16.CPFVtx Q.B → F16.CPFVtx Q.B),
              ∀ v ∈ F16.verts (JOIN3B.CPF Q.chi),
                T v ∈ F16.verts (JOIN3B.CPF Q.chi) ∧
                  (JOIN3B.R0v Q.chi)^[n] (T v) = (JOIN3B.R0v Q.chi)^[m] (F16.act Q.cs w v)) ∧
            ∀ (T : F16.CPFVtx Q.B → F16.CPFVtx Q.B),
              (∀ v ∈ F16.verts (JOIN3B.CPF Q.chi),
                  T v ∈ F16.verts (JOIN3B.CPF Q.chi) ∧
                    (JOIN3B.R0v Q.chi)^[n] (T v) = (JOIN3B.R0v Q.chi)^[m] (F16.act Q.cs w v)) →
                (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(↑m - ↑n) / (↑Q.chi.order + 2))).im = 0 →
                  SHL.Shellable (F16.orbitC (JOIN3B.CPF Q.chi) T)
```

Definitions of the project: [`JOIN3B.R0v`](VERIFY-DEFINITIONS-2.md#def-join3b-r0v), [`JOIN3B.CPF`](VERIFY-DEFINITIONS-2.md#def-join3b-cpf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`JOIN3B.dFix`](VERIFY-DEFINITIONS-2.md#def-join3b-dfix), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`JOIN3B.Pure`](VERIFY-DEFINITIONS-2.md#def-join3b-pure), [`JOIN3B.Rrow`](VERIFY-DEFINITIONS-2.md#def-join3b-rrow), [`JOIN3B.dFixN`](VERIFY-DEFINITIONS-2.md#def-join3b-dfixn), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_8_i' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Join3b.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-j"></a>
**Lean theorem** `ClusterFan.Question_8_8_j` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_j : L85REAL.COR913A

def L85REAL.COR913A : Prop :=
∀ (Q : F18.CoxFactor) (w : Q.G),
  L85REAL.PureShellable (F16.orbitC (F16.cpf Q.cs Q.chi) (F16.act Q.cs w))
    (↑(Module.finrank ℝ ↥(L85REAL.fixS Q 1 w)) - 1)
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85REAL.PureShellable`](VERIFY-DEFINITIONS-2.md#def-l85real-pureshellable), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`L85REAL.fixS`](VERIFY-DEFINITIONS-2.md#def-l85real-fixs), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder).

```text
'ClusterFan.Question_8_8_j' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/L85real.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-k"></a>
**Lean theorem** `ClusterFan.Question_8_8_k` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_k : L85REAL.COR913B

def L85REAL.COR913B : Prop :=
∀ (Q : F18.CoxFactor),
  Even Q.chi.order →
    ∀ (w : Q.G),
      L85REAL.PureShellable
        (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
          (F16.Rx Q.chi)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v))
        (↑(Module.finrank ℝ ↥(L85REAL.fixS Q (-1) w)) - 1)
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85REAL.PureShellable`](VERIFY-DEFINITIONS-2.md#def-l85real-pureshellable), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`L85REAL.fixS`](VERIFY-DEFINITIONS-2.md#def-l85real-fixs), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_8_k' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Even Q.chi.order`.

The proof is in `Library/Steps/L85real.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-l"></a>
**Lean theorem** `ClusterFan.Question_8_8_l` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_l : L85REAL.COR913C

def L85REAL.COR913C : Prop :=
∀ (Q : F18.CoxFactor) (k : ℕ),
  (Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑Q.chi.order + 2))).im = 0 →
    ∀ (w : Q.G),
      SHL.Shellable (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦ (F16.Rx Q.chi)^[k] (F16.act Q.cs w v))
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_8_l' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `(Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑Q.chi.order + 2))).im = 0`.

The proof is in `Library/Steps/L85real.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-m"></a>
**Lean theorem** `ClusterFan.Question_8_8_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_m : P3HT.UNIT_P3P86

def P3HT.UNIT_P3P86 : Prop :=
∀ (Q : F18.CoxFactor) (F : F16.Refl),
  ((∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi), (P3HT.R0 Q F)^[Q.chi.order + 2] v = v) ∧
      ∀ (k : ℕ), 0 < k → k < Q.chi.order + 2 → ∃ v ∈ F16.verts (F16.cpf Q.cs Q.chi), (P3HT.R0 Q F)^[k] v ≠ v) ∧
    (Even Q.chi.order →
        ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
          (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] v =
            { root := -((F16.CoxeterSystem.geometricRepresentation Q.cs) (P3HT.w0 Q)) v.root, pt := -v.pt }) ∧
      (P3HT.NegOne Q →
          Even Q.chi.order ∧
            (∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
                (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] v = F16.act Q.cs (P3HT.w0 Q) v) ∧
              ∀ (w : Q.G),
                (∀ (x : Q.B →₀ ℝ),
                    ((F16.CoxeterSystem.geometricRepresentation Q.cs) (P3HT.w0 Q * w)) x =
                      -((F16.CoxeterSystem.geometricRepresentation Q.cs) w) x) ∧
                  (∀ (k : ℕ),
                      ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
                        (P3HT.R0 Q F)^[k + (Q.chi.order + 2) / 2] (F16.act Q.cs w v) =
                          (P3HT.R0 Q F)^[k] (F16.act Q.cs (P3HT.w0 Q * w) v)) ∧
                    (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                          (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v)) =
                        F16.orbitC (F16.cpf Q.cs Q.chi) (F16.act Q.cs (P3HT.w0 Q * w)) ∧
                      F16.SimpIso (F16.cpf Q.cs Q.chi)
                          (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                            (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs (P3HT.w0 Q) v)) ∧
                        SHL.Shellable
                            (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                              (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v)) ∧
                          F1.IsCM
                            (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                              (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v))) ∧
        (Even Q.chi.order →
            ¬P3HT.NegOne Q →
              F18.IsSimpAut (F16.cpf Q.cs Q.chi) (P3HT.iota Q) ∧
                (∀ (v : F16.CPFVtx Q.B), P3HT.iota Q (P3HT.iota Q v) = v) ∧
                  (∃ v ∈ F16.verts (F16.cpf Q.cs Q.chi), P3HT.iota Q v ≠ v) ∧
                    (∀ (u : Q.G) (v : F16.CPFVtx Q.B),
                        P3HT.iota Q (F16.act Q.cs u (P3HT.iota Q v)) = F16.act Q.cs (P3HT.w0 Q * u * P3HT.w0 Q) v) ∧
                      (∀ (w : Q.G),
                          (∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
                              (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v) =
                                P3HT.iota Q (F16.act Q.cs (P3HT.w0 Q * w) v)) ∧
                            (F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                                (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v)) =
                              F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                                P3HT.iota Q (F16.act Q.cs (P3HT.w0 Q * w) v)) ∧
                        {K : Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) |
                            ∃ (w : Q.G),
                              K =
                                F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                                  (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (F16.act Q.cs w v)} =
                          {K : Finset (Finset (F16.AtomOf (F16.CPFVtx Q.B))) |
                            ∃ (u : Q.G),
                              K =
                                F16.orbitC (F16.cpf Q.cs Q.chi) fun (v : F16.CPFVtx Q.B) ↦
                                  P3HT.iota Q (F16.act Q.cs u v)}) ∧
          (Odd Q.chi.order →
            Odd (Q.chi.order + 2) ∧
              ∀ (k : ℕ),
                (∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi), (P3HT.R0 Q F)^[k] ((P3HT.R0 Q F)^[k] v) = v) →
                  ∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi), (P3HT.R0 Q F)^[k] v = v)
```

Definitions of the project: [`F18.IsSimpAut`](VERIFY-DEFINITIONS-2.md#def-f18-issimpaut), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`P3HT.NegOne`](VERIFY-DEFINITIONS-3.md#def-p3ht-negone), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`P3HT.w0`](VERIFY-DEFINITIONS-3.md#def-p3ht-w0), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`SHL.Shellable`](VERIFY-DEFINITIONS-3.md#def-shl-shellable), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`P3HT.iota`](VERIFY-DEFINITIONS-3.md#def-p3ht-iota), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`P3HT.R0`](VERIFY-DEFINITIONS-3.md#def-p3ht-r0), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_8_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/P3ht.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-8-n"></a>
**Lean theorem** `ClusterFan.Question_8_8_n` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_8_n : FANGAPB.UNIT_FANGAPB
```

This is the same proposition as in `ClusterFan.Theorem_7_16_g`: [statement](#thm-clusterfan-theorem-7-16-g).

```text
'ClusterFan.Question_8_8_n' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

## Question 13.5

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-13-5). Status: question of the paper, no claim.

Note: a question, no claim; the theorems are the known facts that its text states.

<a id="thm-clusterfan-question-8-9-a"></a>
**Lean theorem** `ClusterFan.Question_8_9_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_9_a : FANCHAR.UNIT_FANCHAR
```

This is the same proposition as in `ClusterFan.Proposition_3_10`: [statement](#thm-clusterfan-proposition-3-10).

```text
'ClusterFan.Question_8_9_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Fanchar.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-9-b"></a>
**Lean theorem** `ClusterFan.Question_8_9_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_9_b : REM8.WINLIFT

def REM8.WINLIFT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          FANCHAR.IsWindow χ a a' G →
            (∀ (j : B) (p : ℤ),
                ∃ (n : B → ℤ),
                  (∀ (i : B) (m : ℤ),
                      FANCHAR.time χ (a' j) p - ↑χ.order ≤ FANCHAR.time χ (a i) m ∧
                          FANCHAR.time χ (a i) m ≤ FANCHAR.time χ (a' j) p + 1 ↔
                        m = n i) ∧
                    FANCHAR.lft χ p (a' j) = ∑ i : B, G i j • FANCHAR.lft χ (n i) (a i) ∧
                      (∀ (g : B → ℝ),
                          FANCHAR.lft χ p (a' j) = ∑ i : B, g i • FANCHAR.lft χ (n i) (a i) →
                            ∀ (i : B), g i = G i j) ∧
                        ∀ (i : B),
                          FANCHAR.time χ (a' j) p + 1 - FANCHAR.time χ (a i) (n i) = FANCHAR.Eab χ a a' i j) ∧
              (∀ (i j : B),
                  a i = a' j → (∀ (i' : B), G i' j = if i' = i then 1 else 0) ∧ FANCHAR.Eab χ a a' i j = 1) ∧
                ∀ (ta T : ℤ), T - ↑χ.order ≤ ta ∧ ta ≤ T + 1 ↔ ta - 1 ≤ T ∧ T ≤ ta + ↑χ.order
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Question_8_9_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `FANCHAR.Lists χ a`, `FANCHAR.Lists χ a'`, `FANCHAR.IsWindow χ a a' G`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-9-c"></a>
**Lean theorem** `ClusterFan.Question_8_9_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_9_c : REM8.TYPEA3

def REM8.TYPEA3 : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : F16.Bicolouring cs),
  ∃ (a : Fin 3 → Fin 3 →₀ ℝ) (a' : Fin 3 → Fin 3 →₀ ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ),
    FANCHAR.Lists χ a ∧
      FANCHAR.Lists χ a' ∧
        FANCHAR.IsWindow χ a a' G ∧
          (∃ (U : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)) (D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
              FANCHAR.IsUp χ a a' G U ∧ FANCHAR.IsDn χ a a' G D) ∧
            ∀ (U D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
              FANCHAR.IsUp χ a a' G U →
                FANCHAR.IsDn χ a a' G D →
                  (∀ (m : ℝ), LinearMap.det (m • 1 - (U + D)) = (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1)) ∧
                    ∃ (z : ℂ), z.im ≠ 0 ∧ Module.End.HasEigenvalue (LinearMap.baseChange ℂ (U + D)) z
```

Definitions of the project: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

```text
'ClusterFan.Question_8_9_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-question-8-9-d"></a>
**Lean theorem** `ClusterFan.Question_8_9_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Question_8_9_d : FTCOX.UNIT_FTCOX
```

This is the same proposition as in `ClusterFan.Theorem_9_6_b`: [statement](#thm-clusterfan-theorem-9-6-b).

```text
'ClusterFan.Question_8_9_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `∀ (i : B), i ∈ l`, `l.Nodup`, `FTACY.HeightOf M l ξ`, `c = (List.map cs.simple l).prod`, `γ = χ.prod true * χ.prod false`, `w = FTACY.wO cs c ξ ω`.

The proof is in `Library/Steps/Ftcox.lean`, with a hand proof and a fidelity statement in the comments.

## Example 13.6 (type $A_3$)

Printed text: [`CORRESPONDENCE.md`](ClusterFan/CORRESPONDENCE.md#fan-13-6). Status: formal proof.

Note: the sentence on the labelled dissections for all types A_n quotes the literature and has no Lean theorem.

<a id="thm-clusterfan-example-8-10-a"></a>
**Lean theorem** `ClusterFan.Example_8_10_a` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_a : EXA3.VECTORS

def EXA3.VECTORS : Prop :=
(∃ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs), EXA3.IsA3 cs χ) ∧
  F16.IsIrreducible (CoxeterMatrix.A 3) ∧
    ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
      EXA3.IsA3 cs χ →
        χ.order = 4 ∧
          (∀ (v : Fin 3 →₀ ℝ), ∑ z : Fin 4, EXA3.crd v z = 0) ∧
            Function.Injective EXA3.crd ∧
              (∀ (A : Finset (Fin 4)) (z : Fin 4), EXA3.crd (EXA3.eA A) z = (if z ∈ A then 1 else 0) - ↑A.card / 4) ∧
                (∀ (A : Finset (Fin 4)), EXA3.eA Aᶜ = -EXA3.eA A) ∧
                  (∀ (i : Fin 3), TWM.fundW (CoxeterMatrix.A 3) i = EXA3.eA {z : Fin 4 | z ≤ i.castSucc}) ∧
                    (∀ (w : Equiv.Perm (Fin 4)) (A : Finset (Fin 4)),
                        ((F16.CoxeterSystem.geometricRepresentation cs) w) (EXA3.eA A) =
                          EXA3.eA (Finset.image (⇑w) A)) ∧
                      FUSSPL.lv χ (0, 1) = EXA3.eA {0, 1} ∧
                        FUSSPL.lv χ (1, 0) = EXA3.eA {0} ∧
                          FUSSPL.lv χ (1, 2) = EXA3.eA {0, 1, 2} ∧
                            FUSSPL.lv χ (2, 1) = EXA3.eA {0, 2} ∧
                              FUSSPL.lv χ (3, 2) = EXA3.eA {0, 2, 3} ∧
                                FUSSPL.lv χ (5, 0) = EXA3.eA {3} ∧
                                  EXA3.crd (FUSSPL.dv χ (1, 0)) = ![1, 0, -1, 0] ∧
                                    EXA3.crd (FUSSPL.dv χ (3, 2)) = ![1, -1, 0, 0]
```

Definitions of the project: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`EXA3.crd`](VERIFY-DEFINITIONS-2.md#def-exa3-crd), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`EXA3.eA`](VERIFY-DEFINITIONS-2.md#def-exa3-ea), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_10_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-b"></a>
**Lean theorem** `ClusterFan.Example_8_10_b` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_b : FANGAPBX.ORBITS

def FANGAPBX.ORBITS : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∀ (i : Fin 3),
      TWM.fundW (CoxeterMatrix.A 3) i = EXA3.eA {z : Fin 4 | z ≤ i.castSucc} ∧
        (Set.range fun (w : Equiv.Perm (Fin 4)) ↦
            ((F16.CoxeterSystem.geometricRepresentation cs) w) (TWM.fundW (CoxeterMatrix.A 3) i)) =
          {y : Fin 3 →₀ ℝ | ∃ (A : Finset (Fin 4)), A.card = ↑i + 1 ∧ y = EXA3.eA A}
```

Definitions of the project: [`EXA3.eA`](VERIFY-DEFINITIONS-2.md#def-exa3-ea), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

```text
'ClusterFan.Example_8_10_b' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`.

The proof is in `Library/Steps/Fangapbx.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-c"></a>
**Lean theorem** `ClusterFan.Example_8_10_c` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_c : EXA3.MODEL

def EXA3.MODEL : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∃ (D : FUSS.FussVtx (Fin 3) → Finset (Finset (ZMod 6) × Finset (Fin 4))),
      (∀ (x : ℤ × Fin 3),
          FUSSPL.IsPl χ x →
            ∀ (A : Finset (Fin 4)),
              A.card = ↑x.2 + 1 →
                (∃ (v : FUSS.FussVtx (Fin 3)), EXA3.IsCl χ v x A) ∧
                  ∀ (v : FUSS.FussVtx (Fin 3)), EXA3.IsCl χ v x A → D v = EXA3.ldg x A) ∧
        (∀ v ∈ F16.verts (P1OF.cpfL cs χ 1),
            ∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)),
              FUSSPL.IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 5 ∧ A.card = ↑x.2 + 1 ∧ EXA3.IsCl χ v x A) ∧
          Set.BijOn D ↑(F16.verts (P1OF.cpfL cs χ 1))
              {L : Finset (Finset (ZMod 6) × Finset (Fin 4)) |
                ∃ (x : ℤ × Fin 3) (A : Finset (Fin 4)), FUSSPL.IsPl χ x ∧ A.card = ↑x.2 + 1 ∧ L = EXA3.ldg x A} ∧
            (∀ (F : Finset (Finset (Finset (ZMod 6) × Finset (Fin 4)))),
                (∃ f ∈ P1OF.cpfL cs χ 1, F = Finset.image D f) ↔
                  ∃ (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)),
                    EXA3.LDis 𝒟 f ∧ F = EXA3.ldd 𝒟 f) ∧
              (∀ (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6))
                  (𝒟' : Finset (Finset (Finset (ZMod 6)))) (f' : Fin 4 → Finset (ZMod 6)),
                  EXA3.LDis 𝒟 f → EXA3.LDis 𝒟' f' → EXA3.ldd 𝒟 f = EXA3.ldd 𝒟' f' → 𝒟 = 𝒟' ∧ f = f') ∧
                ∀ v ∈ F16.verts (P1OF.cpfL cs χ 1),
                  ∀ (w : Equiv.Perm (Fin 4)),
                    D (FUSSLEM.thP χ 1 (1, w) v) = EXA3.mv (fun (k : ZMod 6) ↦ k + 1) w (D v) ∧
                      D (FUSSRED.S12 χ 1 false (R3EVEN.fuAct cs w v)) = EXA3.mv (fun (k : ZMod 6) ↦ 1 - k) w (D v) ∧
                        D (FUSSRED.S12 χ 1 true (R3EVEN.fuAct cs w v)) = EXA3.mv (fun (k : ZMod 6) ↦ -k) w (D v)
```

Definitions of the project: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`FUSSRED.S12`](VERIFY-DEFINITIONS.md#def-fussred-s12), [`EXA3.ldd`](VERIFY-DEFINITIONS-2.md#def-exa3-ldd), [`EXA3.ldg`](VERIFY-DEFINITIONS-2.md#def-exa3-ldg), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`EXA3.IsCl`](VERIFY-DEFINITIONS-2.md#def-exa3-iscl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSLEM.thP`](VERIFY-DEFINITIONS-2.md#def-fusslem-thp), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`EXA3.mv`](VERIFY-DEFINITIONS-2.md#def-exa3-mv).

```text
'ClusterFan.Example_8_10_c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-d"></a>
**Lean theorem** `ClusterFan.Example_8_10_d` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_d : EXA3.CLUSTERS

def EXA3.CLUSTERS : Prop :=
EXA3.Dgs.card = 9 ∧
  (∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
      EXA3.IsA3 cs χ →
        Set.BijOn EXA3.dg {x : ℤ × Fin 3 | FUSSPL.IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 5} ↑EXA3.Dgs ∧
          FUSSPL.Cmp χ 1 0 {(0, 1), (1, 0), (1, 2)} ∧
            FUSSPL.Cmp χ 1 0 {(1, 0), (1, 2), (2, 1)} ∧
              FUSSPL.Cmp χ 1 0 {(1, 0), (2, 1), (3, 2)} ∧
                FUSSPL.Cmp χ 1 0 {(1, 0), (3, 2), (5, 0)} ∧
                  {C : Finset (ℤ × Fin 3) | FUSSPL.Cmp χ 1 0 C ∧ C.card = 2}.ncard = 21 ∧
                    {C : Finset (ℤ × Fin 3) | FUSSPL.Cmp χ 1 0 C ∧ C.card = 3}.ncard = 14 ∧
                      (∀ (C : Finset (ℤ × Fin 3)),
                          FUSSPL.Cmp χ 1 0 C →
                            ∃ (C' : Finset (ℤ × Fin 3)), C ⊆ C' ∧ FUSSPL.Cmp χ 1 0 C' ∧ C'.card = 3) ∧
                        ∀ (C : Finset (ℤ × Fin 3)), FUSSPL.Cmp χ 1 0 C → C.card ≤ 3) ∧
    (∃ (T : Finset (Finset (Finset (Finset (ZMod 6))))),
        (∀ (𝒟 : Finset (Finset (Finset (ZMod 6)))),
            𝒟 ∈ T ↔ 𝒟 ⊆ EXA3.Dgs ∧ (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, EXA3.NC d d') ∧ 𝒟.card = 3) ∧
          T.card = 14 ∧
            T =
              EXA3.rots {EXA3.dg (0, 1), EXA3.dg (1, 0), EXA3.dg (1, 2)} ∪
                    EXA3.rots {EXA3.dg (1, 0), EXA3.dg (1, 2), EXA3.dg (2, 1)} ∪
                  EXA3.rots {EXA3.dg (1, 0), EXA3.dg (2, 1), EXA3.dg (3, 2)} ∪
                EXA3.rots {EXA3.dg (1, 0), EXA3.dg (3, 2), EXA3.dg (5, 0)}) ∧
      (EXA3.rots {EXA3.dg (0, 1), EXA3.dg (1, 0), EXA3.dg (1, 2)}).card = 3 ∧
        (EXA3.rots {EXA3.dg (1, 0), EXA3.dg (1, 2), EXA3.dg (2, 1)}).card = 3 ∧
          (EXA3.rots {EXA3.dg (1, 0), EXA3.dg (2, 1), EXA3.dg (3, 2)}).card = 6 ∧
            (EXA3.rots {EXA3.dg (1, 0), EXA3.dg (3, 2), EXA3.dg (5, 0)}).card = 2 ∧
              EXA3.LDis {EXA3.dg (0, 1), EXA3.dg (1, 0), EXA3.dg (1, 2)}
                  ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] ∧
                EXA3.ldd {EXA3.dg (0, 1), EXA3.dg (1, 0), EXA3.dg (1, 2)}
                    ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] =
                  {EXA3.ldg (0, 1) {0, 1}, EXA3.ldg (1, 0) {0}, EXA3.ldg (1, 2) {0, 1, 2}}
```

Definitions of the project: [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.ldd`](VERIFY-DEFINITIONS-2.md#def-exa3-ldd), [`EXA3.dg`](VERIFY-DEFINITIONS-2.md#def-exa3-dg), [`FUSSPL.Cmp`](VERIFY-DEFINITIONS-2.md#def-fusspl-cmp), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3.ldg`](VERIFY-DEFINITIONS-2.md#def-exa3-ldg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`EXA3.rots`](VERIFY-DEFINITIONS-2.md#def-exa3-rots), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3).

```text
'ClusterFan.Example_8_10_d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-e"></a>
**Lean theorem** `ClusterFan.Example_8_10_e` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_e : FANGAPBX.DIAGONALS

def FANGAPBX.DIAGONALS : Prop :=
((∀ d ∈ EXA3.Dgs, ∃ (a : ZMod 6) (b : ZMod 6), d = EXA3.dE a b) ∧
    (∀ (a b : ZMod 6), EXA3.dE a b = EXA3.dE b a) ∧
      ∀ (a b : ZMod 6), EXA3.dE a b ∈ EXA3.Dgs → ∀ P ∈ EXA3.dE a b, ∀ P' ∈ EXA3.dE a b, P ≠ P' → P ∩ P' = {a, b}) ∧
  (∀ (a b c : ZMod 6), EXA3.dE a b ∈ EXA3.Dgs → EXA3.dE a c ∈ EXA3.Dgs → EXA3.NC (EXA3.dE a b) (EXA3.dE a c)) ∧
    ∀ (𝒟 : Finset (Finset (Finset (ZMod 6)))) (f : Fin 4 → Finset (ZMod 6)),
      EXA3.LDis 𝒟 f →
        ∀ (a b : ZMod 6),
          EXA3.dE a b ∈ 𝒟 →
            ∃ (X : Finset (ZMod 6)) (Y : Finset (ZMod 6)),
              X ≠ Y ∧
                (∀ (Z : Finset (ZMod 6)), EXA3.Poly 𝒟 Z ∧ {a, b} ⊆ Z ↔ Z = X ∨ Z = Y) ∧
                  (∃ P ∈ EXA3.dE a b, ∃ P' ∈ EXA3.dE a b, P ≠ P' ∧ X ⊆ P ∧ Y ⊆ P') ∧
                    X ∩ Y = {a, b} ∧
                      (∀ (Z : Finset (ZMod 6)),
                          EXA3.Poly (𝒟.erase (EXA3.dE a b)) Z ↔ Z = X ∪ Y ∨ EXA3.Poly 𝒟 Z ∧ Z ≠ X ∧ Z ≠ Y) ∧
                        ∃ (f' : Fin 4 → Finset (ZMod 6)),
                          EXA3.LDis (𝒟.erase (EXA3.dE a b)) f' ∧
                            {c : Fin 4 | f' c = X ∪ Y} = {c : Fin 4 | f c = X} ∪ {c : Fin 4 | f c = Y} ∧
                              ∀ (c : Fin 4), f c ≠ X → f c ≠ Y → f' c = f c
```

Definitions of the project: [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3.Poly`](VERIFY-DEFINITIONS-2.md#def-exa3-poly).

```text
'ClusterFan.Example_8_10_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fangapbx.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-f"></a>
**Lean theorem** `ClusterFan.Example_8_10_f` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_f : EXA3ORB.REFL1

def EXA3ORB.REFL1 : Prop :=
EXA3ORB.KeepsSides (fun (k : ZMod 6) ↦ 1 - k) (EXA3.dE 2 5) ∧
  EXA3ORB.Exch (fun (k : ZMod 6) ↦ 1 - k) (EXA3.dE 0 4) (EXA3.dE 1 3) ∧
    EXA3.NC (EXA3.dE 0 4) (EXA3.dE 1 3) ∧
      (∀ d ∈ EXA3.Dgs,
          d ≠ EXA3.dE 2 5 →
            d ≠ EXA3.dE 0 4 → d ≠ EXA3.dE 1 3 → EXA3ORB.Cr d (EXA3ORB.im (fun (k : ZMod 6) ↦ 1 - k) d)) ∧
        EXA3ORB.Cr (EXA3.dE 2 5) (EXA3.dE 0 4) ∧
          EXA3ORB.Cr (EXA3.dE 2 5) (EXA3.dE 1 3) ∧
            (EXA3ORB.good fun (k : ZMod 6) ↦ 1 - k) = {{EXA3.dE 2 5}, {EXA3.dE 0 4, EXA3.dE 1 3}}
```

Definitions of the project: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im), [`EXA3ORB.Cr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-cr), [`EXA3ORB.good`](VERIFY-DEFINITIONS-2.md#def-exa3orb-good), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3ORB.KeepsSides`](VERIFY-DEFINITIONS-2.md#def-exa3orb-keepssides), [`EXA3ORB.Exch`](VERIFY-DEFINITIONS-2.md#def-exa3orb-exch).

```text
'ClusterFan.Example_8_10_f' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-g"></a>
**Lean theorem** `ClusterFan.Example_8_10_g` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_g : EXA3ORB.REFL2

def EXA3ORB.REFL2 : Prop :=
EXA3ORB.KeepsSides (fun (k : ZMod 6) ↦ -k) (EXA3.dE 1 5) ∧
  EXA3ORB.KeepsSides (fun (k : ZMod 6) ↦ -k) (EXA3.dE 2 4) ∧
    {5, 0, 1} ∈ EXA3.dE 1 5 ∧
      {2, 3, 4} ∈ EXA3.dE 2 4 ∧
        EXA3ORB.SwapsSides (fun (k : ZMod 6) ↦ -k) (EXA3.dE 0 3) ∧
          EXA3ORB.Exch (fun (k : ZMod 6) ↦ -k) (EXA3.dE 0 2) (EXA3.dE 0 4) ∧
            EXA3.NC (EXA3.dE 0 2) (EXA3.dE 0 4) ∧
              EXA3ORB.Exch (fun (k : ZMod 6) ↦ -k) (EXA3.dE 1 3) (EXA3.dE 3 5) ∧
                EXA3.NC (EXA3.dE 1 3) (EXA3.dE 3 5) ∧
                  EXA3ORB.Exch (fun (k : ZMod 6) ↦ -k) (EXA3.dE 1 4) (EXA3.dE 2 5) ∧
                    EXA3ORB.Cr (EXA3.dE 1 4) (EXA3.dE 2 5) ∧
                      (EXA3ORB.good fun (k : ZMod 6) ↦ -k) = Finset.image EXA3.O5 Finset.univ
```

Definitions of the project: [`EXA3ORB.Cr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-cr), [`EXA3ORB.good`](VERIFY-DEFINITIONS-2.md#def-exa3orb-good), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3ORB.SwapsSides`](VERIFY-DEFINITIONS-2.md#def-exa3orb-swapssides), [`EXA3.O5`](VERIFY-DEFINITIONS-2.md#def-exa3-o5), [`EXA3ORB.KeepsSides`](VERIFY-DEFINITIONS-2.md#def-exa3orb-keepssides), [`EXA3ORB.Exch`](VERIFY-DEFINITIONS-2.md#def-exa3orb-exch).

```text
'ClusterFan.Example_8_10_g' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-h"></a>
**Lean theorem** `ClusterFan.Example_8_10_h` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_h : FCJOINE.LABTWF

def FCJOINE.LABTWF : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∀ (C : Fin 3 → ℤ × Fin 3) (A : Fin 3 → Finset (Fin 4)) (𝒟 : Finset (Finset (Finset (ZMod 6))))
      (T : Fin 4 → Finset (ZMod 6)),
      C = ![(0, 1), (1, 0), (1, 2)] →
        A = ![{0, 1}, {0}, {0, 1, 2}] →
          𝒟 = Finset.image (fun (i : Fin 3) ↦ EXA3.dg (C i)) Finset.univ →
            T = ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] →
              FUSSPL.Cmp χ 1 0 (Finset.image C Finset.univ) ∧
                (∀ (i : Fin 3), FUSSPL.lv χ (C i) = EXA3.eA (A i)) ∧
                  (∀ (X : Finset (ZMod 6)), EXA3.Poly 𝒟 X ↔ ∃ (c : Fin 4), X = T c) ∧
                    ∃ (D : FUSS.FussVtx (Fin 3) → Finset (Finset (ZMod 6) × Finset (Fin 4))),
                      Set.InjOn D ↑(F16.verts (P1OF.cpfL cs χ 1)) ∧
                        (∀ (x : ℤ × Fin 3),
                            FUSSPL.IsPl χ x →
                              ∀ (A' : Finset (Fin 4)),
                                A'.card = ↑x.2 + 1 →
                                  ∀ (v : FUSS.FussVtx (Fin 3)), EXA3.IsCl χ v x A' → D v = EXA3.ldg x A') ∧
                          ∃ (f : Equiv.Perm (Fin 4) → Finset (FUSS.FussVtx (Fin 3))),
                            (∀ (g : Equiv.Perm (Fin 4)),
                                f g ∈ F1.facets (P1OF.cpfL cs χ 1) ∧
                                  ∀ (v : FUSS.FussVtx (Fin 3)),
                                    v ∈ f g ↔ ∃ (i : Fin 3), EXA3.IsCl χ v (C i) (Finset.image (⇑g) (A i))) ∧
                              (∀ (g : Equiv.Perm (Fin 4)),
                                  (EXA3.LDis 𝒟 fun (c : Fin 4) ↦ T (g⁻¹ c)) ∧
                                    Finset.image D (f g) = EXA3.ldd 𝒟 fun (c : Fin 4) ↦ T (g⁻¹ c)) ∧
                                (∀ (t : Fin 4 → Finset (ZMod 6)),
                                    EXA3.LDis 𝒟 t ↔ ∃ (g : Equiv.Perm (Fin 4)), t = fun (c : Fin 4) ↦ T (g⁻¹ c)) ∧
                                  Function.Injective f ∧
                                    Set.BijOn (fun (g : Equiv.Perm (Fin 4)) (c : Fin 4) ↦ T (g⁻¹ c)) Set.univ
                                        {t : Fin 4 → Finset (ZMod 6) | EXA3.LDis 𝒟 t} ∧
                                      {t : Fin 4 → Finset (ZMod 6) | EXA3.LDis 𝒟 t}.ncard = 24
```

Definitions of the project: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3.ldd`](VERIFY-DEFINITIONS-2.md#def-exa3-ldd), [`EXA3.eA`](VERIFY-DEFINITIONS-2.md#def-exa3-ea), [`EXA3.dg`](VERIFY-DEFINITIONS-2.md#def-exa3-dg), [`FUSSPL.Cmp`](VERIFY-DEFINITIONS-2.md#def-fusspl-cmp), [`EXA3.Poly`](VERIFY-DEFINITIONS-2.md#def-exa3-poly), [`EXA3.ldg`](VERIFY-DEFINITIONS-2.md#def-exa3-ldg), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`EXA3.IsCl`](VERIFY-DEFINITIONS-2.md#def-exa3-iscl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

```text
'ClusterFan.Example_8_10_h' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`, `C = ![(0, 1), (1, 0), (1, 2)]`, `A = ![{0, 1}, {0}, {0, 1, 2}]`, `𝒟 = Finset.image (fun (i : Fin 3) ↦ EXA3.dg (C i)) Finset.univ`, `T = ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}]`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-i"></a>
**Lean theorem** `ClusterFan.Example_8_10_i` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_i : REM8.FANTEXT

def REM8.FANTEXT : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      (∀ E ∈ F16.gammaC χ,
          E.card + 1 = Fintype.card B →
            ∃ (x : B →₀ ℝ) (x' : B →₀ ℝ),
              x ≠ x' ∧
                x ∉ E ∧
                  x' ∉ E ∧ ∀ (C : Finset (B →₀ ℝ)), F74.IsCluster χ C ∧ E ⊆ C ↔ C = insert x E ∨ C = insert x' E) ∧
        (∀ (b b' : B → B →₀ ℝ) (i0 : B),
            FANCHAR.Lists χ b →
              FANCHAR.Lists χ b' →
                (∀ (e : B), e ≠ i0 → b e = b' e) →
                  b i0 ≠ b' i0 →
                    ∀ (s : ℤ) (n : B → ℤ) (q : ℤ),
                      (∀ (e : B), s ≤ FANCHAR.time χ (b e) (n e) ∧ FANCHAR.time χ (b e) (n e) ≤ s + ↑χ.order + 1) →
                        s ≤ FANCHAR.time χ (b' i0) q →
                          FANCHAR.time χ (b' i0) q ≤ s + ↑χ.order + 1 →
                            ∃ (L : (B →₀ ℝ) →ₗ[ℝ] ℝ),
                              (∀ (v : B →₀ ℝ),
                                  L v = 0 ↔
                                    v ∈
                                      Submodule.span ℝ
                                        ((fun (e : B) ↦ FANCHAR.lft χ (n e) (b e)) '' {e : B | e ≠ i0})) ∧
                                0 < L (FANCHAR.lft χ (n i0) (b i0)) ∧ L (FANCHAR.lft χ q (b' i0)) < 0) ∧
          ∀ (ω : B → B →₀ ℝ),
            F74.IsFundamentalWeights M ω →
              ∀ (s : ℤ) (v : B →₀ ℝ),
                ∃! p : Finset (ℤ × B) × (ℤ × B → ℝ),
                  FANPLACE.Fam χ ω (s - 1) p.1 ∧
                    (∀ z ∈ p.1, 0 < p.2 z) ∧ (∀ z ∉ p.1, p.2 z = 0) ∧ v = ∑ z ∈ p.1, p.2 z • FANPLACE.dd χ z
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.Fam`](VERIFY-DEFINITIONS.md#def-fanplace-fam), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsCluster`](VERIFY-DEFINITIONS.md#def-f74-iscluster), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_10_i' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Rem8.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-j"></a>
**Lean theorem** `ClusterFan.Example_8_10_j` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_j : VIII10B.UNIT_VIII10B
```

This is the same proposition as in `ClusterFan.Lemma_10_1_c`: [statement](#thm-clusterfan-lemma-10-1-c).

```text
'ClusterFan.Example_8_10_j' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/Viii10b.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-k"></a>
**Lean theorem** `ClusterFan.Example_8_10_k` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_k : EXA3ORB.LABELLINGS

def EXA3ORB.LABELLINGS : Prop :=
{d ∈ EXA3.Dgs | ∃ P ∈ d, P.card = 3}.card = 6 ∧
  (∀ d ∈ EXA3.Dgs, (∃ P ∈ d, P.card = 3) → {f : Fin 4 → Finset (ZMod 6) | EXA3.LDis {d} f}.ncard = 4) ∧
    (∀ d ∈ EXA3.Dgs, (¬∃ P ∈ d, P.card = 3) ↔ ∃ (k : ZMod 6), d = EXA3.dE k (k + 3)) ∧
      (Finset.image (fun (k : ZMod 6) ↦ EXA3.dE k (k + 3)) Finset.univ).card = 3 ∧
        (∀ (k : ZMod 6), {f : Fin 4 → Finset (ZMod 6) | EXA3.LDis {EXA3.dE k (k + 3)} f}.ncard = 6) ∧
          {𝒟 ∈ Finset.powersetCard 2 EXA3.Dgs | ∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, EXA3.NC d d'}.card = 21 ∧
            ∀ d ∈ EXA3.Dgs,
              ∀ d' ∈ EXA3.Dgs, d ≠ d' → EXA3.NC d d' → {f : Fin 4 → Finset (ZMod 6) | EXA3.LDis {d, d'} f}.ncard = 12
```

Definitions of the project: [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3ORB.decNC`](VERIFY-DEFINITIONS-2.md#def-exa3orb-decnc), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs).

```text
'ClusterFan.Example_8_10_k' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-l"></a>
**Lean theorem** `ClusterFan.Example_8_10_l` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_l : EXA3.FACENUMBERS

def EXA3.FACENUMBERS : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∀ (w : Equiv.Perm (Fin 4)),
      EXA3.HasF (P1OF.cpfL cs χ 1) (42, 252, 336) ∧
        EXA3.HasF (EXA3.KS χ false w) (EXA3.np2 w + EXA3.n2 w, 0, 0) ∧
          EXA3.HasF (EXA3.KS χ false w) (EXA3.tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w) ∧
            EXA3.HasF (EXA3.KS χ true w)
                (2 * EXA3.n1 w + EXA3.nq2 w + 2 * EXA3.n2 w,
                  EXA3.n1 w * (EXA3.n1 w - 1) + 2 * EXA3.n1 w * EXA3.n2 w +
                    if EXA3.n2 w = 4 then 4 * EXA3.nq2 w else 0,
                  0) ∧
              EXA3.HasF (EXA3.KS χ true w) (EXA3.tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w) ∧
                EXA3.EDGES χ w ∧
                  ∀ (j : ℤ),
                    (j % 6 = 0 →
                        EXA3.HasF (EXA3.KR χ j w)
                            (EXA3.tb (42, 252, 336) (18, 42, 0) (6, 0, 0) (6, 0, 0) (0, 0, 0) w) ∧
                          (EXA3.KR χ j w).card =
                            1 + 6 * EXA3.n1 w + 3 * EXA3.np2 w + EXA3.tb (252 + 336) 42 0 0 0 w) ∧
                      (j % 6 = 3 →
                          EXA3.HasF (EXA3.KR χ j w) (EXA3.tb (0, 0, 0) (6, 0, 0) (24, 48, 0) (0, 0, 0) (6, 0, 0) w) ∧
                            (EXA3.KR χ j w).card = 1 + 3 * EXA3.nq2 w + 3 * EXA3.n2 w + EXA3.tb 0 0 48 0 0 w) ∧
                        (j % 6 = 2 ∨ j % 6 = 4 →
                            EXA3.HasF (EXA3.KR χ j w) (EXA3.tb (0, 0, 0) (0, 0, 0) (0, 0, 0) (6, 0, 0) (0, 0, 0) w)) ∧
                          (j % 6 = 1 ∨ j % 6 = 5 → EXA3.KR χ j w = {∅})
```

Definitions of the project: [`EXA3.HasF`](VERIFY-DEFINITIONS-2.md#def-exa3-hasf), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`EXA3.KS`](VERIFY-DEFINITIONS-2.md#def-exa3-ks), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`EXA3.n2`](VERIFY-DEFINITIONS-2.md#def-exa3-n2), [`EXA3.tb`](VERIFY-DEFINITIONS-2.md#def-exa3-tb), [`EXA3.n1`](VERIFY-DEFINITIONS-2.md#def-exa3-n1), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`EXA3.nq2`](VERIFY-DEFINITIONS-2.md#def-exa3-nq2), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`EXA3.EDGES`](VERIFY-DEFINITIONS-2.md#def-exa3-edges), [`EXA3.np2`](VERIFY-DEFINITIONS-2.md#def-exa3-np2), [`EXA3.KR`](VERIFY-DEFINITIONS-2.md#def-exa3-kr).

```text
'ClusterFan.Example_8_10_l' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-m"></a>
**Lean theorem** `ClusterFan.Example_8_10_m` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_m : EXA3.CLASSES

def EXA3.CLASSES : Prop :=
(∀ (w : Equiv.Perm (Fin 4)),
    (EXA3.n1 w, EXA3.n2 w, EXA3.np2 w, EXA3.nq2 w) =
      EXA3.tb (4, 0, 6, 0) (2, 2, 2, 0) (0, 4, 2, 4) (1, 0, 0, 0) (0, 0, 0, 2) w) ∧
  (∀ (w w' : Equiv.Perm (Fin 4)), IsConj w w' ↔ EXA3.n1 w = EXA3.n1 w' ∧ EXA3.n2 w = EXA3.n2 w') ∧
    (EXA3.n1 1, EXA3.n2 1) = (4, 0) ∧
      (EXA3.n1 (Equiv.swap 0 1), EXA3.n2 (Equiv.swap 0 1)) = (2, 2) ∧
        (EXA3.n1 (Equiv.swap 0 1 * Equiv.swap 2 3), EXA3.n2 (Equiv.swap 0 1 * Equiv.swap 2 3)) = (0, 4) ∧
          (EXA3.n1 (Equiv.swap 0 1 * Equiv.swap 1 2), EXA3.n2 (Equiv.swap 0 1 * Equiv.swap 1 2)) = (1, 0) ∧
            (EXA3.n1 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3),
                EXA3.n2 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)) =
              (0, 0)
```

Definitions of the project: [`EXA3.n2`](VERIFY-DEFINITIONS-2.md#def-exa3-n2), [`EXA3.tb`](VERIFY-DEFINITIONS-2.md#def-exa3-tb), [`EXA3.n1`](VERIFY-DEFINITIONS-2.md#def-exa3-n1), [`EXA3.nq2`](VERIFY-DEFINITIONS-2.md#def-exa3-nq2), [`EXA3.np2`](VERIFY-DEFINITIONS-2.md#def-exa3-np2).

```text
'ClusterFan.Example_8_10_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-n"></a>
**Lean theorem** `ClusterFan.Example_8_10_n` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_n : EXA3.UNIT_EXA3

def EXA3.UNIT_EXA3 : Prop :=
EXA3.BRIDGE ∧
  EXA3.VECTORS ∧ EXA3.MODEL ∧ EXA3.CLUSTERS ∧ EXA3.CLASSES ∧ EXA3.FACENUMBERS ∧ EXA3.DIMENSIONS ∧ EXA3.CUBE
```

Definitions of the project: [`EXA3.BRIDGE`](VERIFY-DEFINITIONS-2.md#def-exa3-bridge).

```text
'ClusterFan.Example_8_10_n' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-o"></a>
**Lean theorem** `ClusterFan.Example_8_10_o` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_o : FCJOINE.TABLEFT

def FCJOINE.TABLEFT : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∀ (w : Equiv.Perm (Fin 4)) (d : ℕ),
      d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker →
        d = EXA3.tb 3 3 3 1 1 w ∧
          (F1.IsCM (EXA3.KS χ false w) ∧ F1.IsCM (EXA3.KS χ true w)) ∧
            (∀ (b : Bool),
                Module.Free ℤ (F1.homology (EXA3.KS χ b w) (F1.dim (EXA3.KS χ b w))) ∧
                  Module.finrank ℤ (F1.homology (EXA3.KS χ b w) (F1.dim (EXA3.KS χ b w))) = EXA3.tb 5 3 5 1 1 w ∧
                    ∀ (i : ℤ), i ≠ F1.dim (EXA3.KS χ b w) → Subsingleton (F1.homology (EXA3.KS χ b w) i)) ∧
              (d = 3 →
                  F1.dim (EXA3.KS χ false w) = 0 ∧
                    F1.dim (EXA3.KS χ true w) = 1 ∧
                      Module.finrank ℤ (F1.homology (EXA3.KS χ false w) 0) + 1 =
                          {A ∈ EXA3.KS χ false w | A.card = 1}.card ∧
                        (P1CONN.gr (EXA3.KS χ true w) ∅).Connected) ∧
                (d = 1 →
                    EXA3.KS χ false w = {∅} ∧
                      {A ∈ EXA3.KS χ true w | A.card = 1}.card = 2 ∧ ∀ A ∈ EXA3.KS χ true w, A.card ≤ 1) ∧
                  (w = 1 →
                    (P1CONN.gr (EXA3.KS χ true w) ∅).Connected ∧
                      {A ∈ EXA3.KS χ true w | A.card = 1}.card = 8 ∧
                        {A ∈ EXA3.KS χ true w | A.card = 2}.card = 12 ∧
                          Module.finrank ℤ (F1.homology (EXA3.KS χ true w) 1) = 5 ∧
                            Nonempty (F1.homology (EXA3.KS χ false w) 0 ≃ₗ[ℤ] Fin 5 → ℤ) ∧
                              Nonempty (F1.cohomology (EXA3.KS χ true w) 1 ≃ₗ[ℤ] Fin 5 → ℤ))
```

Definitions of the project: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`P1CONN.gr`](VERIFY-DEFINITIONS-3.md#def-p1conn-gr), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`EXA3.KS`](VERIFY-DEFINITIONS-2.md#def-exa3-ks), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`EXA3.tb`](VERIFY-DEFINITIONS-2.md#def-exa3-tb), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Example_8_10_o' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`, `d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-p"></a>
**Lean theorem** `ClusterFan.Example_8_10_p` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_p : L80S.UNIT_L80SGN

def L80S.UNIT_L80SGN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
  [inst_3 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs) (w : W), L80S.SphereNumbersEq cs χ w
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`L80S.SphereNumbersEq`](VERIFY-DEFINITIONS-2.md#def-l80s-spherenumberseq).

```text
'ClusterFan.Example_8_10_p' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`.

The proof is in `Library/Steps/L80sgn.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-q"></a>
**Lean theorem** `ClusterFan.Example_8_10_q` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_q : FANJOIN.EX65
```

This is the same proposition as in `ClusterFan.Example_6_5`: [statement](#thm-clusterfan-example-6-5).

```text
'ClusterFan.Example_8_10_q' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `F74.IsFundamentalWeights M ω`, `FANJOIN.IsStar cs st`, `F74.IsDecoration cs χ k`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-r"></a>
**Lean theorem** `ClusterFan.Example_8_10_r` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_r : EXA3.CUBE

def EXA3.CUBE : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    (∀ (i j : Fin 3),
        ((F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3)) (EXA3.uv i)) (EXA3.uv j) =
          if i = j then 1 / 8 else 0) ∧
      (∀ (A : Finset (Fin 4)), EXA3.Cor A → EXA3.eA A = ∑ i : Fin 3, ↑(EXA3.sg A i) • EXA3.uv i) ∧
        Set.BijOn EXA3.sg {A : Finset (Fin 4) | EXA3.Cor A} {ε : Fin 3 → ℤ | ∀ (i : Fin 3), ε i = 1 ∨ ε i = -1} ∧
          (∀ (A : Finset (Fin 4)),
              A.card = 2 → ∃ (i : Fin 3), (1 / 2) • EXA3.eA A = EXA3.uv i ∨ (1 / 2) • EXA3.eA A = -EXA3.uv i) ∧
            (∀ (i : Fin 3),
                ∃ (A : Finset (Fin 4)) (A' : Finset (Fin 4)),
                  A.card = 2 ∧ A'.card = 2 ∧ EXA3.uv i = (1 / 2) • EXA3.eA A ∧ -EXA3.uv i = (1 / 2) • EXA3.eA A') ∧
              (∃ (v : Finset (Fin 4) → FUSS.FussVtx (Fin 3)),
                  (∀ (A : Finset (Fin 4)),
                      A.card = 2 →
                        v A ∈ F16.verts (P1OF.cpfL cs χ 1) ∧ FUSSRAY.ray χ 1 false (v A) = (EXA3.eA A, 0)) ∧
                    ∀ (F : Finset (F16.AtomOf (FUSS.FussVtx (Fin 3)))),
                      F ∈ EXA3.KS χ false 1 ↔ F = ∅ ∨ ∃ (A : Finset (Fin 4)), A.card = 2 ∧ F = {{ val := {v A} }}) ∧
                ∃ (v : Finset (Fin 4) → FUSS.FussVtx (Fin 3)),
                  (∀ (A : Finset (Fin 4)),
                      EXA3.Cor A → v A ∈ F16.verts (P1OF.cpfL cs χ 1) ∧ FUSSRAY.ray χ 1 true (v A) = (EXA3.eA A, 0)) ∧
                    ∀ (F : Finset (F16.AtomOf (FUSS.FussVtx (Fin 3)))),
                      F ∈ EXA3.KS χ true 1 ↔
                        F = ∅ ∨
                          (∃ (A : Finset (Fin 4)), EXA3.Cor A ∧ F = {{ val := {v A} }}) ∨
                            ∃ (A : Finset (Fin 4)) (A' : Finset (Fin 4)),
                              EXA3.Cor A ∧
                                EXA3.Cor A' ∧
                                  {i : Fin 3 | EXA3.sg A i ≠ EXA3.sg A' i}.card = 1 ∧
                                    F = {{ val := {v A} }, { val := {v A'} }}
```

Definitions of the project: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`EXA3.sg`](VERIFY-DEFINITIONS-2.md#def-exa3-sg), [`EXA3.eA`](VERIFY-DEFINITIONS-2.md#def-exa3-ea), [`EXA3.KS`](VERIFY-DEFINITIONS-2.md#def-exa3-ks), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`EXA3.Cor`](VERIFY-DEFINITIONS-2.md#def-exa3-cor), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`EXA3.uv`](VERIFY-DEFINITIONS-2.md#def-exa3-uv), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray).

```text
'ClusterFan.Example_8_10_r' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-s"></a>
**Lean theorem** `ClusterFan.Example_8_10_s` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_s : FANGAPB.NEGJ

def FANGAPB.NEGJ : Prop :=
∀ (Q : F18.CoxFactor) (j : ℤ) (w : Q.G),
  (∀ v ∈ F16.verts (F16.cpf Q.cs Q.chi),
      F16.Sx Q.chi (FANGAPB.rowZ Q.chi (j, 1) (F16.Sx Q.chi v)) = FANGAPB.rowZ Q.chi (-j, 1) v) ∧
    F16.SimpIso (FANGAPB.KZ Q (j, w)) (FANGAPB.KZ Q (-j, w))
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANGAPB.rowZ`](VERIFY-DEFINITIONS.md#def-fangapb-rowz), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz).

```text
'ClusterFan.Example_8_10_s' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-t"></a>
**Lean theorem** `ClusterFan.Example_8_10_t` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_t : EXA3ORB.ROT1

def EXA3ORB.ROT1 : Prop :=
∀ (j : ZMod 6),
  j = 1 ∨ j = -1 →
    (∀ d ∈ EXA3.Dgs, EXA3ORB.Cr d (EXA3ORB.im (fun (k : ZMod 6) ↦ k + j) d)) ∧
      (EXA3ORB.good fun (k : ZMod 6) ↦ k + j) = ∅
```

Definitions of the project: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im), [`EXA3ORB.Cr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-cr), [`EXA3ORB.good`](VERIFY-DEFINITIONS-2.md#def-exa3orb-good), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs).

```text
'ClusterFan.Example_8_10_t' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `j = 1 ∨ j = -1`.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-u"></a>
**Lean theorem** `ClusterFan.Example_8_10_u` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_u : EXA3ORB.SWAP12

def EXA3ORB.SWAP12 : Prop :=
∀ d ∈ EXA3.Dgs,
  ∀ d' ∈ EXA3.Dgs,
    d ≠ d' →
      EXA3.NC d d' →
        ∃ (Q : Finset (ZMod 6)),
          (∀ (X : Finset (ZMod 6)), EXA3.Poly {d, d'} X ∧ X.card = 4 ↔ X = Q) ∧
            (∀ (f : Fin 4 → Finset (ZMod 6)),
                EXA3.LDis {d, d'} f →
                  (EXA3ORB.Kept (fun (k : ZMod 6) ↦ k) (Equiv.swap 0 1) {d, d'} f ↔ f 0 = Q ∧ f 1 = Q)) ∧
              {f : Fin 4 → Finset (ZMod 6) |
                    EXA3.LDis {d, d'} f ∧ EXA3ORB.Kept (fun (k : ZMod 6) ↦ k) (Equiv.swap 0 1) {d, d'} f}.ncard =
                2
```

Definitions of the project: [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3.Poly`](VERIFY-DEFINITIONS-2.md#def-exa3-poly), [`EXA3ORB.Kept`](VERIFY-DEFINITIONS-2.md#def-exa3orb-kept).

```text
'ClusterFan.Example_8_10_u' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `d ∈ EXA3.Dgs`, `d' ∈ EXA3.Dgs`, `d ≠ d'`, `EXA3.NC d d'`.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-v"></a>
**Lean theorem** `ClusterFan.Example_8_10_v` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_v : EXA3ORB.ROT2

def EXA3ORB.ROT2 : Prop :=
(∀ (j : ZMod 6),
    j = 2 ∨ j = -2 →
      (∀ (k : ZMod 6),
          EXA3.dE k (k + 3) ∈ EXA3.Dgs ∧
            EXA3ORB.Cr (EXA3.dE k (k + 3)) (EXA3ORB.im (fun (x : ZMod 6) ↦ x + j) (EXA3.dE k (k + 3)))) ∧
        (∀ d ∈ EXA3ORB.T0, EXA3ORB.orb (fun (x : ZMod 6) ↦ x + j) d = EXA3ORB.T0) ∧
          (∀ d ∈ EXA3ORB.T1, EXA3ORB.orb (fun (x : ZMod 6) ↦ x + j) d = EXA3ORB.T1) ∧
            (EXA3ORB.good fun (x : ZMod 6) ↦ x + j) = {EXA3ORB.T0, EXA3ORB.T1}) ∧
  (∀ d ∈ EXA3.Dgs, (∀ (k : ZMod 6), d ≠ EXA3.dE k (k + 3)) ↔ d ∈ EXA3ORB.T0 ∨ d ∈ EXA3ORB.T1) ∧
    EXA3ORB.T0.card = 3 ∧
      EXA3ORB.T1.card = 3 ∧
        Disjoint EXA3ORB.T0 EXA3ORB.T1 ∧
          (¬∀ d ∈ EXA3ORB.T0, ∀ d' ∈ EXA3ORB.T1, EXA3ORB.Cr d d') ∧
            (EXA3.dE 0 2 ∈ EXA3ORB.T0 ∧ EXA3.dE 3 5 ∈ EXA3ORB.T1 ∧ EXA3.NC (EXA3.dE 0 2) (EXA3.dE 3 5)) ∧
              (∀ d ∈ EXA3ORB.T0, {d' ∈ EXA3ORB.T1 | ¬EXA3.NC d d'}.card = 2) ∧
                (∀ d' ∈ EXA3ORB.T1, {d ∈ EXA3ORB.T0 | ¬EXA3.NC d' d}.card = 2) ∧
                  ∀ (𝒟 : Finset (Finset (Finset (ZMod 6)))),
                    (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, EXA3.NC d d') → ¬(EXA3ORB.T0 ⊆ 𝒟 ∧ EXA3ORB.T1 ⊆ 𝒟)
```

Definitions of the project: [`EXA3ORB.im`](VERIFY-DEFINITIONS-2.md#def-exa3orb-im), [`EXA3ORB.Cr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-cr), [`EXA3ORB.good`](VERIFY-DEFINITIONS-2.md#def-exa3orb-good), [`EXA3ORB.T1`](VERIFY-DEFINITIONS-2.md#def-exa3orb-t1), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3ORB.decNC`](VERIFY-DEFINITIONS-2.md#def-exa3orb-decnc), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3ORB.orb`](VERIFY-DEFINITIONS-2.md#def-exa3orb-orb), [`EXA3ORB.T0`](VERIFY-DEFINITIONS-2.md#def-exa3orb-t0).

```text
'ClusterFan.Example_8_10_v' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-w"></a>
**Lean theorem** `ClusterFan.Example_8_10_w` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_w : EXA3ORB.CYCLE3

def EXA3ORB.CYCLE3 : Prop :=
∀ (j : ZMod 6),
  j = 2 ∨ j = -2 →
    ∀ (O : Finset (Finset (Finset (ZMod 6)))),
      O = EXA3ORB.T0 ∨ O = EXA3ORB.T1 →
        ∀ (w : Equiv.Perm (Fin 4)),
          (w.IsThreeCycle →
              {f : Fin 4 → Finset (ZMod 6) | EXA3.LDis O f ∧ EXA3ORB.Kept (fun (k : ZMod 6) ↦ k + j) w O f}.ncard =
                3) ∧
            (¬w.IsThreeCycle →
              ∀ (f : Fin 4 → Finset (ZMod 6)), EXA3.LDis O f → ¬EXA3ORB.Kept (fun (k : ZMod 6) ↦ k + j) w O f)
```

Definitions of the project: [`EXA3.LDis`](VERIFY-DEFINITIONS-2.md#def-exa3-ldis), [`EXA3ORB.T1`](VERIFY-DEFINITIONS-2.md#def-exa3orb-t1), [`EXA3ORB.Kept`](VERIFY-DEFINITIONS-2.md#def-exa3orb-kept), [`EXA3ORB.T0`](VERIFY-DEFINITIONS-2.md#def-exa3orb-t0).

```text
'ClusterFan.Example_8_10_w' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `j = 2 ∨ j = -2`, `O = EXA3ORB.T0 ∨ O = EXA3ORB.T1`.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-x"></a>
**Lean theorem** `ClusterFan.Example_8_10_x` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_x : EXA3ORB.ROT3

def EXA3ORB.ROT3 : Prop :=
((Finset.image (fun (k : ZMod 6) ↦ EXA3.dE k (k + 3)) Finset.univ).card = 3 ∧
    (∀ (k : ZMod 6),
        EXA3.dE k (k + 3) ∈ EXA3.Dgs ∧ EXA3ORB.SwapsSides (fun (x : ZMod 6) ↦ x + 3) (EXA3.dE k (k + 3))) ∧
      ∀ (k k' : ZMod 6),
        EXA3.dE k (k + 3) ≠ EXA3.dE k' (k' + 3) → EXA3ORB.Cr (EXA3.dE k (k + 3)) (EXA3.dE k' (k' + 3))) ∧
  ((Finset.image EXA3ORB.Pr Finset.univ).card = 3 ∧
      (∀ (k : ZMod 6),
          EXA3ORB.Pr k ⊆ EXA3.Dgs ∧
            EXA3ORB.Exch (fun (x : ZMod 6) ↦ x + 3) (EXA3.dE k (k + 2)) (EXA3.dE (k + 3) (k + 5)) ∧
              EXA3.NC (EXA3.dE k (k + 2)) (EXA3.dE (k + 3) (k + 5))) ∧
        (∀ d ∈ EXA3.Dgs, (∀ (k : ZMod 6), d ≠ EXA3.dE k (k + 3)) ↔ ∃ (k : ZMod 6), d ∈ EXA3ORB.Pr k) ∧
          (EXA3ORB.good fun (x : ZMod 6) ↦ x + 3) =
            Finset.image (fun (k : ZMod 6) ↦ {EXA3.dE k (k + 3)}) Finset.univ ∪ Finset.image EXA3ORB.Pr Finset.univ) ∧
    ((¬∀ (k k' : ZMod 6), EXA3ORB.Pr k ≠ EXA3ORB.Pr k' → ∀ d ∈ EXA3ORB.Pr k, ∀ d' ∈ EXA3ORB.Pr k', EXA3ORB.Cr d d') ∧
        EXA3ORB.Pr 0 ≠ EXA3ORB.Pr 1 ∧
          EXA3.dE 0 2 ∈ EXA3ORB.Pr 0 ∧ EXA3.dE 4 0 ∈ EXA3ORB.Pr 1 ∧ EXA3.NC (EXA3.dE 0 2) (EXA3.dE 4 0)) ∧
      ((∀ (k k' : ZMod 6),
            EXA3ORB.Pr k ≠ EXA3ORB.Pr k' → ∀ d ∈ EXA3ORB.Pr k, {d' ∈ EXA3ORB.Pr k' | ¬EXA3.NC d d'}.card = 1) ∧
          ∀ (k k' : ZMod 6),
            EXA3ORB.Pr k ≠ EXA3ORB.Pr k' →
              ∀ (𝒟 : Finset (Finset (Finset (ZMod 6)))),
                (∀ d ∈ 𝒟, ∀ d' ∈ 𝒟, EXA3.NC d d') → ¬(EXA3ORB.Pr k ⊆ 𝒟 ∧ EXA3ORB.Pr k' ⊆ 𝒟)) ∧
        ∀ (k : ZMod 6),
          EXA3ORB.Pr (k + 2) = EXA3ORB.Pr (k + 5) ∧
            (∀ d ∈ EXA3ORB.Pr (k + 2), EXA3ORB.Cr (EXA3.dE k (k + 3)) d) ∧
              ∀ (m : ZMod 6), EXA3ORB.Pr m ≠ EXA3ORB.Pr (k + 2) → ∀ d ∈ EXA3ORB.Pr m, EXA3.NC (EXA3.dE k (k + 3)) d
```

Definitions of the project: [`EXA3ORB.Cr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-cr), [`EXA3ORB.good`](VERIFY-DEFINITIONS-2.md#def-exa3orb-good), [`EXA3.NC`](VERIFY-DEFINITIONS-2.md#def-exa3-nc), [`EXA3.dE`](VERIFY-DEFINITIONS-2.md#def-exa3-de), [`EXA3ORB.decNC`](VERIFY-DEFINITIONS-2.md#def-exa3orb-decnc), [`EXA3.Dgs`](VERIFY-DEFINITIONS-2.md#def-exa3-dgs), [`EXA3ORB.SwapsSides`](VERIFY-DEFINITIONS-2.md#def-exa3orb-swapssides), [`EXA3ORB.Pr`](VERIFY-DEFINITIONS-2.md#def-exa3orb-pr), [`EXA3ORB.Exch`](VERIFY-DEFINITIONS-2.md#def-exa3orb-exch).

```text
'ClusterFan.Example_8_10_x' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-y"></a>
**Lean theorem** `ClusterFan.Example_8_10_y` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_y : EXA3.DIMENSIONS

def EXA3.DIMENSIONS : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∀ (w : Equiv.Perm (Fin 4)),
      Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker = EXA3.tb 3 3 3 1 1 w ∧
        ∀ (j : ℤ),
          LCTRE.rchi (EXA3.KR χ j w) = -(-5) ^ Module.finrank ℂ ↥(FUSSLEM.AP cs χ 1 (j, w) - 1).ker ∧
            Module.finrank ℂ ↥(FUSSLEM.AP cs χ 1 (j, w) - 1).ker =
              if j % 6 = 0 then EXA3.tb 3 2 1 1 0 w
              else if j % 6 = 3 then EXA3.tb 0 1 2 0 1 w else if j % 6 = 2 ∨ j % 6 = 4 then EXA3.tb 0 0 0 1 0 w else 0
```

Definitions of the project: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`EXA3.tb`](VERIFY-DEFINITIONS-2.md#def-exa3-tb), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`FUSSLEM.AP`](VERIFY-DEFINITIONS-2.md#def-fusslem-ap), [`EXA3.KR`](VERIFY-DEFINITIONS-2.md#def-exa3-kr).

```text
'ClusterFan.Example_8_10_y' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`.

The proof is in `Library/Steps/Exa3.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-z"></a>
**Lean theorem** `ClusterFan.Example_8_10_z` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_z : FCJOINE.TABRIGHT

def FCJOINE.TABRIGHT : Prop :=
∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : F16.Bicolouring cs),
  EXA3.IsA3 cs χ →
    ∀ (j : ℤ) (w : Equiv.Perm (Fin 4)) (s : ℕ),
      s = Module.finrank ℂ ↥(FUSSLEM.AP cs χ 1 (j, w) - 1).ker →
        (s =
            if j % 6 = 0 then EXA3.tb 3 2 1 1 0 w
            else
              if j % 6 = 3 then EXA3.tb 0 1 2 0 1 w else if j % 6 = 2 ∨ j % 6 = 4 then EXA3.tb 0 0 0 1 0 w else 0) ∧
          F1.IsCM (EXA3.KR χ j w) ∧
            F1.dim (EXA3.KR χ j w) = ↑s - 1 ∧
              (∀ (i : ℤ), i ≠ ↑s - 1 → Subsingleton (F1.homology (EXA3.KR χ j w) i)) ∧
                Module.Free ℤ (F1.homology (EXA3.KR χ j w) (↑s - 1)) ∧
                  Module.finrank ℤ (F1.homology (EXA3.KR χ j w) (↑s - 1)) = 5 ^ s ∧
                    Module.finrank ℤ (F1.homology (EXA3.KR χ j w) (↑s - 1)) = (χ.order + 1) ^ s ∧
                      (∀ (F : ℕ × ℕ × ℕ),
                          EXA3.HasF (EXA3.KR χ j w) F →
                            ↑(Module.finrank ℤ (F1.homology (EXA3.KR χ j w) (↑s - 1))) =
                              (-1) ^ (s + 1) * (-1 + ↑F.1 - ↑F.2.1 + ↑F.2.2)) ∧
                        (Module.finrank ℤ (F1.homology (EXA3.KR χ j w) (↑s - 1)) =
                            if j % 6 = 0 then EXA3.tb 125 25 5 5 1 w
                            else
                              if j % 6 = 3 then EXA3.tb 1 5 25 1 5 w
                              else if j % 6 = 2 ∨ j % 6 = 4 then EXA3.tb 1 1 1 5 1 w else 1) ∧
                          (s = 0 → EXA3.KR χ j w = {∅})
```

Definitions of the project: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`EXA3.HasF`](VERIFY-DEFINITIONS-2.md#def-exa3-hasf), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`EXA3.tb`](VERIFY-DEFINITIONS-2.md#def-exa3-tb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`EXA3.IsA3`](VERIFY-DEFINITIONS-2.md#def-exa3-isa3), [`FUSSLEM.AP`](VERIFY-DEFINITIONS-2.md#def-fusslem-ap), [`EXA3.KR`](VERIFY-DEFINITIONS-2.md#def-exa3-kr), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

```text
'ClusterFan.Example_8_10_z' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `EXA3.IsA3 cs χ`, `s = Module.finrank ℂ ↥(FUSSLEM.AP cs χ 1 (j, w) - 1).ker`.

The proof is in `Library/Steps/Fcjoine.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-za"></a>
**Lean theorem** `ClusterFan.Example_8_10_za` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_za : FANGAPB.MAIN1
```

This is the same proposition as in `ClusterFan.Main_Theorem_a`: [entry 1.1](VERIFY.md#entry-1-1).

```text
'ClusterFan.Example_8_10_za' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zb"></a>
**Lean theorem** `ClusterFan.Example_8_10_zb` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_zb : EXA3ORB.UNIT_EXA3ORB

def EXA3ORB.UNIT_EXA3ORB : Prop :=
EXA3ORB.DIAGS ∧
  EXA3ORB.REFL1 ∧
    EXA3ORB.REFL2 ∧
      EXA3ORB.ROT1 ∧ EXA3ORB.ROT2 ∧ EXA3ORB.ROT3 ∧ EXA3ORB.KEPT ∧ EXA3ORB.LABELLINGS ∧ EXA3ORB.SWAP12 ∧ EXA3ORB.CYCLE3
```

Definitions of the project: [`EXA3ORB.DIAGS`](VERIFY-DEFINITIONS-2.md#def-exa3orb-diags), [`EXA3ORB.KEPT`](VERIFY-DEFINITIONS-2.md#def-exa3orb-kept-2).

```text
'ClusterFan.Example_8_10_zb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Exa3orb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zc"></a>
**Lean theorem** `ClusterFan.Example_8_10_zc` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_zc : FANGAPB.CONJ

def FANGAPB.CONJ : Prop :=
∀ (Q : F18.CoxFactor) (g w : Q.G),
  (∀ (j : ℤ),
      FANGAPB.KZ Q (j, g * w * g⁻¹) =
          Finset.image (fun (A : Finset (F16.AtomOf (F16.CPFVtx Q.B))) ↦ Finset.image (P6KCONJ.atomAct Q.cs g) A)
            (FANGAPB.KZ Q (j, w)) ∧
        F16.SimpIso (FANGAPB.KZ Q (j, w)) (FANGAPB.KZ Q (j, g * w * g⁻¹))) ∧
    ∀ (F : F16.Refl),
      F16.Kfw Q.cs Q.chi F (g * w * g⁻¹) =
          Finset.image (fun (A : Finset (F16.AtomOf (F16.CPFVtx Q.B))) ↦ Finset.image (P6KCONJ.atomAct Q.cs g) A)
            (F16.Kfw Q.cs Q.chi F w) ∧
        F16.SimpIso (F16.Kfw Q.cs Q.chi F w) (F16.Kfw Q.cs Q.chi F (g * w * g⁻¹))
```

Definitions of the project: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.SimpIso`](VERIFY-DEFINITIONS.md#def-f16-simpiso), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`P6KCONJ.atomAct`](VERIFY-DEFINITIONS-3.md#def-p6kconj-atomact), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`FANGAPB.KZ`](VERIFY-DEFINITIONS.md#def-fangapb-kz).

```text
'ClusterFan.Example_8_10_zc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none.

The proof is in `Library/Steps/Fangapb.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zd"></a>
**Lean theorem** `ClusterFan.Example_8_10_zd` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_zd : FANJOIN.THMC
```

This is the same proposition as in `ClusterFan.Theorem_C`: [entry 1.11](VERIFY.md#entry-1-11).

```text
'ClusterFan.Example_8_10_zd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `d = Module.finrank ℝ ↥((F16.CoxeterSystem.geometricRepresentation cs) w ^ 2 - 1).ker`.

The proof is in `Library/Steps/Fanjoin.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-ze"></a>
**Lean theorem** `ClusterFan.Example_8_10_ze` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Example_8_10_ze : JOIN7A.UNIT_JOIN7A

def JOIN7A.UNIT_JOIN7A : Prop :=
JOIN7A.Cor3_3 ∧ JOIN7A.Prop5_3 ∧ JOIN7A.Cor5_8 ∧ JOIN7A.Prop5_10 ∧ JOIN7A.Thm5_11 ∧ JOIN7A.Prop5_12 ∧ JOIN7A.Bridge
```

Definitions of the project: [`JOIN7A.Prop5_3`](VERIFY-DEFINITIONS-2.md#def-join7a-prop5-3), [`JOIN7A.Cor3_3`](VERIFY-DEFINITIONS-2.md#def-join7a-cor3-3), [`JOIN7A.Cor5_8`](VERIFY-DEFINITIONS-2.md#def-join7a-cor5-8), [`JOIN7A.Prop5_10`](VERIFY-DEFINITIONS-2.md#def-join7a-prop5-10), [`JOIN7A.Thm5_11`](VERIFY-DEFINITIONS-2.md#def-join7a-thm5-11), [`JOIN7A.Prop5_12`](VERIFY-DEFINITIONS-2.md#def-join7a-prop5-12), [`JOIN7A.Bridge`](VERIFY-DEFINITIONS-2.md#def-join7a-bridge).

```text
'ClusterFan.Example_8_10_ze' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Join7a.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zf"></a>
**Lean theorem** `ClusterFan.Example_8_10_zf` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_zf.{u_1} {α : Type u_1} [Fintype α] {m h : ℕ} {σ : Equiv.Perm α} (hmo : Odd m)
  (hN : Even (Fintype.card α)) (hN0 : 0 < Fintype.card α) (hh : 2 * h = m * Fintype.card α) :
  P4TR.orbSum (P4TR.YP α m (2 * h + 2)) (P4TR.gM σ h) =
    -(P4TR.sz {C ∈ P4TR.cycs σ | Odd C.card}.card *
        P4TR.Φ m (Fintype.card α) (∑ C ∈ P4TR.cycs σ with Odd C.card, C.card) {C ∈ P4TR.cycs σ | Even C.card}.card)
```

Definitions of the project: [`P4TR.orbSum`](VERIFY-DEFINITIONS-3.md#def-p4tr-orbsum), [`P4TR.LV`](VERIFY-DEFINITIONS-3.md#def-p4tr-lv), [`P4TR.YP`](VERIFY-DEFINITIONS-3.md#def-p4tr-yp), [`P4TR.gM`](VERIFY-DEFINITIONS-3.md#def-p4tr-gm), [`P4TR.sz`](VERIFY-DEFINITIONS-3.md#def-p4tr-sz), [`P4TR.cycs`](VERIFY-DEFINITIONS-3.md#def-p4tr-cycs), [`P4TR.Φ`](VERIFY-DEFINITIONS-3.md#def-p4tr).

```text
'ClusterFan.Example_8_10_zf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Odd m`, `Even (Fintype.card α)`, `0 < Fintype.card α`, `2 * h = m * Fintype.card α`.

The proof is in `Library/Steps/P4nfeven.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zg"></a>
**Lean theorem** `ClusterFan.Example_8_10_zg` (import `ClusterFan.Separate`).

```lean
theorem ClusterFan.Example_8_10_zg : FANONE.UNIT_FANONE

def FANONE.UNIT_FANONE : Prop :=
FANONE.EXACTLYONE ∧ FANONE.ATONE ∧ FANONE.RANKONE
```

Definitions of the project: [`FANONE.ATONE`](VERIFY-DEFINITIONS-2.md#def-fanone-atone).

```text
'ClusterFan.Example_8_10_zg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Fanone.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zh"></a>
**Lean theorem** `ClusterFan.Example_8_10_zh` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_zh : FUSSRAY.UNIT_FUSSRAY

def FUSSRAY.UNIT_FUSSRAY : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
            (∀ (w : W),
                R3EVEN.fuAct cs w v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                  ∀ (b : Bool), FUSSRAY.ray χ m b (R3EVEN.fuAct cs w v) = (FUSSRAY.wL cs w) (FUSSRAY.ray χ m b v)) ∧
              R3EVEN.fuR χ m v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                R3EVEN.fuS χ m v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                  (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m false v) = FUSSRAY.ray χ m true v ∧
                    (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m true (R3EVEN.fuR χ m v)) =
                        FUSSRAY.ray χ m false v ∧
                      FUSSRAY.cj (FUSSRAY.ray χ m false v) =
                          FUSSRAY.ray χ m false ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)) ∧
                        FUSSRAY.cj (FUSSRAY.ray χ m true v) =
                          FUSSRAY.ray χ m true ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m + 1] (R3EVEN.fuS χ m v))) ∧
          (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
              ∀ (b : Bool),
                FUSSRAY.ray χ m b v ≠ 0 ∧
                  ∀ v' ∈ F16.verts (P1OF.cpfL cs χ m),
                    ∀ (b' : Bool) (c : ℝ),
                      0 < c → FUSSRAY.ray χ m b v = c • FUSSRAY.ray χ m b' v' → b = b' ∧ v = v') ∧
            (∀ t ∈ P1OF.cpfL cs χ m,
                ∀ (b : Bool),
                  LinearIndependent ℝ
                    (Sum.elim (fun (v : ↥t) ↦ FUSSRAY.ray χ m b ↑v) fun (v : ↥t) ↦
                      (ROTCM.rotL B (Real.pi / 2)) (FUSSRAY.ray χ m b ↑v))) ∧
              (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                  (R3EVEN.fuR χ m)^[m * χ.order + 2] v = v ∧
                    (∀ (j : ℕ), 0 < j → j < m * χ.order + 2 → (R3EVEN.fuR χ m)^[j] v ≠ v) ∧
                      R3EVEN.fuS χ m (R3EVEN.fuS χ m v) = v ∧
                        R3EVEN.fuS χ m (R3EVEN.fuR χ m (R3EVEN.fuS χ m (R3EVEN.fuR χ m v))) = v) ∧
                (∀ (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℕ × W)),
                    ∀ Λ ∈ ROTCM.orbitS (FUSSRAY.cpfmOn cs χ m Y) (FUSSRAY.rotT χ m '' H),
                      2 * Λ.card ≤ Module.finrank ℝ ↥(FUSSRAY.eigS χ m Y H)) ∧
                  ∀ (j : ℕ),
                    0 < j →
                      j < m * χ.order + 2 → ∀ t ∈ P1OF.cpfL cs χ m, Finset.image (R3EVEN.fuR χ m)^[j] t = t → t = ∅
```

Definitions of the project: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSSRAY.eigS`](VERIFY-DEFINITIONS-2.md#def-fussray-eigs), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

```text
'ClusterFan.Example_8_10_zh' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: `Finite W`, `F16.IsIrreducible M`, `1 ≤ m`.

The proof is in `Library/Steps/Fussray.lean`, with a hand proof and a fidelity statement in the comments.

<a id="thm-clusterfan-example-8-10-zi"></a>
**Lean theorem** `ClusterFan.Example_8_10_zi` (import `ClusterFan.Statements`).

```lean
theorem ClusterFan.Example_8_10_zi : REM1.UNIT_REM1

def REM1.UNIT_REM1 : Prop :=
REM1.FIRST ∧
  REM1.PIF ∧
    REM1.SLICES ∧
      REM1.TIES ∧
        REM1.COL ∧
          REM1.FREE ∧
            REM1.ORTH ∧
              REM1.NCFACE ∧
                REM1.NCNOTE ∧
                  REM1.FLATS ∧
                    REM1.MULTI ∧
                      REM1.NEIGH ∧
                        REM1.YMAP ∧
                          REM1.WALLS ∧
                            REM1.GOOD ∧
                              REM1.LIFTREM ∧
                                REM1.GRAPHCM ∧
                                  REM1.COST2 ∧
                                    REM1.TAB2 ∧
                                      REM1.PLANE ∧
                                        REM1.FIGPOS ∧
                                          REM1.TWEX ∧
                                            REM1.KJEX ∧
                                              REM1.FACTS ∧
                                                REM1.FLAT4 ∧
                                                  REM1.UNIQ ∧
                                                    REM1.APPFACTS ∧
                                                      REM1.EFORM ∧
                                                        REM1.DESPOL ∧
                                                          REM1.LINKCM ∧
                                                            REM1.EXPORB ∧
                                                              REM1.CLCOUNT ∧
                                                                REM1.INDORD ∧
                                                                  REM1.PHI ∧
                                                                    REM1.RJOIN ∧
                                                                      REM1.FNUM ∧
                                                                        REM1.WPROD ∧
                                                                          REM1.EXCH ∧
                                                                            REM1.WFXF ∧
                                                                              REM1.NEGIM ∧
                                                                                REM1.THETA ∧ REM1.ROOTS ∧ REM1.XZERO
```

Definitions of the project: [`REM1.NEIGH`](VERIFY-DEFINITIONS-3.md#def-rem1-neigh), [`REM1.INDORD`](VERIFY-DEFINITIONS-3.md#def-rem1-indord), [`REM1.EFORM`](VERIFY-DEFINITIONS-3.md#def-rem1-eform), [`REM1.XZERO`](VERIFY-DEFINITIONS-3.md#def-rem1-xzero), [`REM1.PLANE`](VERIFY-DEFINITIONS-3.md#def-rem1-plane), [`REM1.THETA`](VERIFY-DEFINITIONS-3.md#def-rem1-theta), [`REM1.LIFTREM`](VERIFY-DEFINITIONS-3.md#def-rem1-liftrem), [`REM1.FIRST`](VERIFY-DEFINITIONS-3.md#def-rem1-first), [`REM1.FACTS`](VERIFY-DEFINITIONS-3.md#def-rem1-facts), [`REM1.NCFACE`](VERIFY-DEFINITIONS-3.md#def-rem1-ncface), [`REM1.FLATS`](VERIFY-DEFINITIONS-3.md#def-rem1-flats), [`REM1.MULTI`](VERIFY-DEFINITIONS-3.md#def-rem1-multi), [`REM1.WFXF`](VERIFY-DEFINITIONS-3.md#def-rem1-wfxf), [`REM1.CLCOUNT`](VERIFY-DEFINITIONS-3.md#def-rem1-clcount), [`REM1.FLAT4`](VERIFY-DEFINITIONS-3.md#def-rem1-flat4), [`REM1.SLICES`](VERIFY-DEFINITIONS-3.md#def-rem1-slices), [`REM1.YMAP`](VERIFY-DEFINITIONS-3.md#def-rem1-ymap), [`REM1.TAB2`](VERIFY-DEFINITIONS-3.md#def-rem1-tab2), [`REM1.RJOIN`](VERIFY-DEFINITIONS-3.md#def-rem1-rjoin), [`REM1.COL`](VERIFY-DEFINITIONS-3.md#def-rem1-col), [`REM1.EXPORB`](VERIFY-DEFINITIONS-3.md#def-rem1-exporb), [`REM1.LINKCM`](VERIFY-DEFINITIONS-3.md#def-rem1-linkcm), [`REM1.ROOTS`](VERIFY-DEFINITIONS-3.md#def-rem1-roots), [`REM1.PIF`](VERIFY-DEFINITIONS-3.md#def-rem1-pif), [`REM1.APPFACTS`](VERIFY-DEFINITIONS-3.md#def-rem1-appfacts), [`REM1.UNIQ`](VERIFY-DEFINITIONS-3.md#def-rem1-uniq), [`REM1.EXCH`](VERIFY-DEFINITIONS-3.md#def-rem1-exch), [`REM1.PHI`](VERIFY-DEFINITIONS-3.md#def-rem1-phi), [`REM1.FIGPOS`](VERIFY-DEFINITIONS-3.md#def-rem1-figpos), [`REM1.KJEX`](VERIFY-DEFINITIONS-3.md#def-rem1-kjex), [`REM1.ORTH`](VERIFY-DEFINITIONS-3.md#def-rem1-orth), [`REM1.GOOD`](VERIFY-DEFINITIONS-3.md#def-rem1-good), [`REM1.TIES`](VERIFY-DEFINITIONS-3.md#def-rem1-ties), [`REM1.NEGIM`](VERIFY-DEFINITIONS-3.md#def-rem1-negim), [`REM1.TWEX`](VERIFY-DEFINITIONS-3.md#def-rem1-twex), [`REM1.COST2`](VERIFY-DEFINITIONS-3.md#def-rem1-cost2), [`REM1.NCNOTE`](VERIFY-DEFINITIONS-3.md#def-rem1-ncnote), [`REM1.WALLS`](VERIFY-DEFINITIONS-3.md#def-rem1-walls), [`REM1.FREE`](VERIFY-DEFINITIONS-3.md#def-rem1-free), [`REM1.WPROD`](VERIFY-DEFINITIONS-3.md#def-rem1-wprod), [`REM1.DESPOL`](VERIFY-DEFINITIONS-3.md#def-rem1-despol), [`REM1.FNUM`](VERIFY-DEFINITIONS-3.md#def-rem1-fnum).

```text
'ClusterFan.Example_8_10_zi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.
- Conditions in front of the statement: none; conditions inside the statement belong to its clauses.

The proof is in `Library/Steps/Rem1.lean`, with a hand proof and a fidelity statement in the comments.
