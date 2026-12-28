# Definitions, part 3: further definitions

This file belongs to `VERIFY.md`. It has 751 definitions, directly or indirectly used by the statements, in the order of their files. The text is what Lean prints for the compiled definition. The sentence is, with a few exceptions, the first sentence of the comment in the source; where the source has no comment that can stand alone, there is no sentence. Definitions of Mathlib are not listed.

## File `Library/Steps/Ltj.lean`

<a id="def-rhop-bw"></a>
**`RHOP.bw`** (line 909). `b(u)`: the number of odd branch components of `u`.

```lean
def RHOP.bw : (Q : F18.CoxFactor) → Q.G → ℕ :=
fun (Q : F18.CoxFactor) (u : Q.G) ↦ (RHOP.oddComps Q u).ncard
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`RHOP.oddComps`](VERIFY-DEFINITIONS-2.md#def-rhop-oddcomps).

<a id="def-rhop-corrj"></a>
**`RHOP.corrJ`** (line 913). `corr_J(u)`: the sum over the odd branch components of `-2` if the branch node of the diagram of `W` lies in `J` and `+2` if not (`J` = white for `F = S`, black for `F = SR`).

```lean
def RHOP.corrJ : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G) ↦
  ↑(RHOP.bw Q u) * if ∃ (b : Q.B), DIMC.Br Q b ∧ HXRF.InJ Q F b then -2 else 2
```

Uses: [`HXRF.InJ`](VERIFY-DEFINITIONS-3.md#def-hxrf-inj), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`RHOP.bw`](VERIFY-DEFINITIONS-3.md#def-rhop-bw), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`DIMC.Br`](VERIFY-DEFINITIONS-3.md#def-dimc-br).

<a id="def-rhop-fixp"></a>
**`RHOP.fixP`** (line 918). `dim Fix(u)`.

```lean
def RHOP.fixP : (Q : F18.CoxFactor) → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (u : Q.G) ↦ ↑(Module.finrank ℝ ↥(HXRF.grp Q u - LinearMap.id).ker)
```

Uses: [`HXRF.grp`](VERIFY-DEFINITIONS-3.md#def-hxrf-grp), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-rhop-fixn"></a>
**`RHOP.fixN`** (line 921). `dim Fix(-u)`.

```lean
def RHOP.fixN : (Q : F18.CoxFactor) → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (u : Q.G) ↦ ↑(Module.finrank ℝ ↥(HXRF.grp Q u + LinearMap.id).ker)
```

Uses: [`HXRF.grp`](VERIFY-DEFINITIONS-3.md#def-hxrf-grp), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-rhop-sizej"></a>
**`RHOP.sizeJ`** (line 925). The size of `J`.

```lean
def RHOP.sizeJ : F18.CoxFactor → F16.Refl → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) ↦ ↑{j : Q.B | HXRF.InJ Q F j}.card
```

Uses: [`HXRF.InJ`](VERIFY-DEFINITIONS-3.md#def-hxrf-inj), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-rhop-sizej-prime"></a>
**`RHOP.sizeJ'`** (line 929). The size of `J'`.

```lean
def RHOP.sizeJ' : F18.CoxFactor → F16.Refl → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) ↦ ↑{j : Q.B | ¬HXRF.InJ Q F j}.card
```

Uses: [`HXRF.InJ`](VERIFY-DEFINITIONS-3.md#def-hxrf-inj), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-rhop-twor"></a>
**`RHOP.twoR`** (line 932). `2 r_J(u) = dim Fix(u) + dim Fix(-u) + |J| - |J'| - corr_J(u)` (the closed formula, times 2).

```lean
def RHOP.twoR : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G) ↦
  RHOP.fixP Q u + RHOP.fixN Q u + RHOP.sizeJ Q F - RHOP.sizeJ' Q F - RHOP.corrJ Q F u
```

Uses: [`RHOP.sizeJ'`](VERIFY-DEFINITIONS-3.md#def-rhop-sizej-prime), [`RHOP.fixP`](VERIFY-DEFINITIONS-3.md#def-rhop-fixp), [`RHOP.fixN`](VERIFY-DEFINITIONS-3.md#def-rhop-fixn), [`RHOP.sizeJ`](VERIFY-DEFINITIONS-3.md#def-rhop-sizej), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`RHOP.corrJ`](VERIFY-DEFINITIONS-3.md#def-rhop-corrj), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-ltj-vt"></a>
**`LTJ.Vt`** (line 1217). The vertex type of `CPF(W)`: its vertices (the `v` with `{v}` a face of `cpf`), as a subtype (finite, linearly ordered).

```lean
@[reducible] def LTJ.Vt : F18.CoxFactor → Type :=
fun (Q : F18.CoxFactor) ↦ ↥(F16.verts (F16.cpf Q.cs Q.chi))
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-ltj-xc"></a>
**`LTJ.Xc`** (line 1221). `CPF(W)` on its vertex type:

```lean
def LTJ.Xc : (Q : F18.CoxFactor) → Finset (Finset (LTJ.Vt Q)) :=
fun (Q : F18.CoxFactor) ↦
  {s : Finset (LTJ.Vt Q) |
    Finset.map (Function.Embedding.subtype fun (v : F16.CPFVtx Q.B) ↦ v ∈ F16.verts (F16.cpf Q.cs Q.chi)) s ∈
      F16.cpf Q.cs Q.chi}
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`LTJ.Vt`](VERIFY-DEFINITIONS-3.md#def-ltj-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-ltj-induced"></a>
**`LTJ.Induced`** (line 1225). `φ` is the family of maps induced on the reduced rational homology `H k = H~_(k-1)(CPF(W); ℚ)` by the permutation `g` of the vertices (TRO's characterisation: `φ k [z] = [z']` whenever `z'` is the image chain of the cycle `z`).

```lean
def LTJ.Induced : (Q : F18.CoxFactor) →
  Equiv.Perm (LTJ.Vt Q) → ((k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k) → Prop :=
fun (Q : F18.CoxFactor) (g : Equiv.Perm (LTJ.Vt Q))
    (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k) ↦
  ∀ (k : ℕ) (z z' : ↥(LCTRO.Z (LTJ.Vt Q) (LTJ.Xc Q) k)),
    ↑z' = (LCTRO.gC (LTJ.Xc Q) g k) ↑z →
      (φ k) (LCTRO.hcls (LTJ.Vt Q) (LTJ.Xc Q) k z) = LCTRO.hcls (LTJ.Vt Q) (LTJ.Xc Q) k z'
```

Uses: [`LTJ.Xc`](VERIFY-DEFINITIONS-3.md#def-ltj-xc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`LCTRO.gC`](VERIFY-DEFINITIONS.md#def-lctro-gc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`LTJ.Vt`](VERIFY-DEFINITIONS-3.md#def-ltj-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`LCTRO.hcls`](VERIFY-DEFINITIONS.md#def-lctro-hcls), [`LCTRO.Z`](VERIFY-DEFINITIONS.md#def-lctro-z), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`LCTRO.Fc`](VERIFY-DEFINITIONS.md#def-lctro-fc), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath).

<a id="def-ltj-sg"></a>
**`LTJ.sg`** (line 1251). 

```lean
def LTJ.sg : ℤ → ℚ :=
fun (k : ℤ) ↦ ↑↑((-1) ^ k)
```

## File `Library/Steps/Mlweak.lean`

<a id="def-mlweak-cnd"></a>
**`MLWEAK.Cnd`** (line 18). Condition (1) of Lemma 11.6 for two sets of places: `⟨d_a, l_b⟩ = 0` for all `a ∈ C` and `b ∈ D` with `h + 1 ≤ t_b - t_a ≤ L - 1`.

```lean
def MLWEAK.Cnd : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) ↦
  ∀ a ∈ C,
    ∀ b ∈ D,
      ↑χ.order + 1 ≤ b.1 - a.1 →
        b.1 - a.1 ≤ VIII11C.per χ m - 1 → FANPLACE.ip M (FANPLACE.dd χ a) (FANPLACE.ll χ ω b) = 0
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-mlweak-lfs"></a>
**`MLWEAK.Lfs`** (line 22). The set of all lifts of the labels of the cluster that `a` lists.

```lean
def MLWEAK.Lfs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → [DecidableEq B] → [Finite W] → F16.Bicolouring cs → (B → B →₀ ℝ) → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B] [Finite W]
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) ↦
  {y : ℤ × B | FANCONE.Lif χ a y}
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-mlweak-window"></a>
**`MLWEAK.WINDOW`** (line 25). The independence of the vectors of the lifts of an `m`-cluster in a window `[s - h, s + h]`, `m ≥ 2`.

```lean
def MLWEAK.WINDOW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (C : Set (ℤ × B)),
    VIII11C.MCl χ ω st m C →
      ∀ (s : ℤ),
        ∀ w ∈ VIII11C.As C fun (t : ℤ) ↦ s - ↑χ.order ≤ t ∧ t ≤ s + ↑χ.order,
          ((Finsupp.linearCombination ℝ (FANPLACE.ll χ ω)) w = 0 → w = 0) ∧ ((VIII11C.Rh χ) w = 0 → w = 0)
```

Uses: [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.As`](VERIFY-DEFINITIONS-3.md#def-viii11c-as), [`VIII11C.Rh`](VERIFY-DEFINITIONS-3.md#def-viii11c-rh), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-mlweak-matw"></a>
**`MLWEAK.MATW`** (line 40). Equation (11.6) and Lemma 11.7 (1), (3) for two `m`-clusters with condition (1) of Lemma 11.6 only, `m ≥ 2`.

```lean
def MLWEAK.MATW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → [DecidableEq B] → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B]
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (C D : Set (ℤ × B)),
    VIII11C.MCl χ ω st m C →
      VIII11C.MCl χ ω st m D →
        MLWEAK.Cnd χ ω m C D →
          (∀ a ∈ C,
              ∀ b ∈ D,
                1 ≤ a.1 - b.1 →
                  a.1 - b.1 ≤ VIII11C.per χ m - ↑χ.order - 1 →
                    FANPLACE.ip M (FANPLACE.dd χ b) (FANPLACE.ll χ ω a) = 0) ∧
            (∃ (G : ℤ × B → ℤ × B → ℝ), VIII11M.IsG χ m C D G) ∧
              (∃ (K : ℤ × B → ℤ × B → ℝ), VIII11M.IsK χ m C D K) ∧
                ∀ (G K : ℤ × B → ℤ × B → ℝ),
                  VIII11M.IsG χ m C D G →
                    VIII11M.IsK χ m C D K →
                      (∀ a ∈ C,
                          ∀ b ∈ D,
                            0 ≤ b.1 - a.1 →
                              b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → G a b ≠ 0 ∨ K b a ≠ 0 → b.1 - a.1 ≤ ↑χ.order) ∧
                        (∀ a ∈ C, (fun₀ | a => 1) = ∑ b ∈ VIII11M.Wn χ m D a.1, K b a • VIII11M.tb χ m C G b) ∧
                          (LinearIndependent ℝ fun (b : ↑D) ↦ VIII11M.tb χ m C G ↑b) ∧
                            Submodule.span ℝ (Set.range fun (b : ↑D) ↦ VIII11M.tb χ m C G ↑b) =
                                Finsupp.supported ℝ ℝ C ∧
                              (∀ a ∈ C,
                                  ∀ b ∈ D,
                                    0 ≤ b.1 - a.1 →
                                      b.1 - a.1 ≤ VIII11M.Lp χ m - 1 →
                                        ∀ (k : ℤ),
                                          G (FUSSPL.shk χ st m k a) (FUSSPL.shk χ st m k b) = G a b ∧
                                            K (FUSSPL.shk χ st m k b) (FUSSPL.shk χ st m k a) = K b a) ∧
                                ∀ (x z : B → ℤ × B),
                                  VIII11M.Enu χ st m C x →
                                    VIII11M.Enu χ st m D z →
                                      VIII11M.Gm χ st m G x z * VIII11M.Km χ st m K x z = 1 ∧
                                        ∀ (i j : B),
                                          VIII11M.Gm χ st m G x z i j ≠ 0 ∨ VIII11M.Km χ st m K x z j i ≠ 0 →
                                            1 ≤ VIII11M.Eab χ st m (x i) (z j) ∧
                                              VIII11M.Eab χ st m (x i) (z j) ≤ ↑χ.order + 1
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`VIII11M.Km`](VERIFY-DEFINITIONS-3.md#def-viii11m-km), [`MLWEAK.Cnd`](VERIFY-DEFINITIONS-3.md#def-mlweak-cnd), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11M.tb`](VERIFY-DEFINITIONS-3.md#def-viii11m-tb), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.IsK`](VERIFY-DEFINITIONS-3.md#def-viii11m-isk), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-mlweak-charw"></a>
**`MLWEAK.CHARW`** (line 69). Proposition 11.8 for two `m`-clusters with condition (1) of Lemma 11.6 only, `m ≥ 2`.

```lean
def MLWEAK.CHARW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → [DecidableEq B] → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B]
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (C D : Set (ℤ × B)),
    VIII11C.MCl χ ω st m C →
      VIII11C.MCl χ ω st m D →
        MLWEAK.Cnd χ ω m C D →
          ∀ (G : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B),
            VIII11M.IsG χ m C D G →
              VIII11M.Enu χ st m C x →
                VIII11M.Enu χ st m D z →
                  (∀ (s : ℤ), ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w : ℤ × B →₀ ℝ, VIII11M.IsPr χ m C D G s u w) ∧
                    Module.Finite ℝ (VIII11M.CutQ χ st m C D G) ∧
                      (∃! U : Module.End ℝ (VIII11M.CutQ χ st m C D G), VIII11M.IsUpp χ st m C D G U) ∧
                        (∃! D' : Module.End ℝ (VIII11M.CutQ χ st m C D G), VIII11M.IsDnn χ st m C D G D') ∧
                          ∀ (U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)),
                            VIII11M.IsUpp χ st m C D G U →
                              VIII11M.IsDnn χ st m C D G D' →
                                ∀ (q μ : ℝ),
                                  (Matrix.of fun (i j : B) ↦
                                        (Polynomial.eval μ
                                              (Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1)) +
                                            q *
                                              Polynomial.eval μ
                                                (Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1 - 1))) *
                                          VIII11M.Gm χ st m G x z i j).det =
                                    (VIII11M.Gm χ st m G x z).det * LinearMap.det ((μ + q) • 1 - U - D' - q • (U * D'))
```

Uses: [`MLWEAK.Cnd`](VERIFY-DEFINITIONS-3.md#def-mlweak-cnd), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.IsDnn`](VERIFY-DEFINITIONS-3.md#def-viii11m-isdnn), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut), [`VIII11M.IsPr`](VERIFY-DEFINITIONS-3.md#def-viii11m-ispr), [`VIII11M.IsUpp`](VERIFY-DEFINITIONS-3.md#def-viii11m-isupp).

<a id="def-mlweak-cutw"></a>
**`MLWEAK.CUTW`** (line 91). Lemma 11.11, Proposition 11.12, Lemma 11.13 and Proposition 11.15 for two `m`-clusters with condition (1) of Lemma 11.6 only, `m ≥ 2`.

```lean
def MLWEAK.CUTW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → [DecidableEq B] → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B]
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (C D : Set (ℤ × B)),
    VIII11C.MCl χ ω st m C →
      VIII11C.MCl χ ω st m D →
        MLWEAK.Cnd χ ω m C D →
          VIII11C.CUTS χ ω m C D ∧
            VIII11C.MX χ ω st m C D ∧
              VIII11C.MCONES χ ω st m C D ∧ VIII11C.MSPAN χ ω m C D ∧ VIII11C.MCONTRACT χ ω m C D
```

Uses: [`VIII11C.MCONTRACT`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcontract), [`MLWEAK.Cnd`](VERIFY-DEFINITIONS-3.md#def-mlweak-cnd), [`VIII11C.MX`](VERIFY-DEFINITIONS-3.md#def-viii11c-mx), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`VIII11C.MSPAN`](VERIFY-DEFINITIONS-3.md#def-viii11c-mspan), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.MCONES`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcones), [`VIII11C.CUTS`](VERIFY-DEFINITIONS-3.md#def-viii11c-cuts).

<a id="def-mlweak-bridge"></a>
**`MLWEAK.BRIDGE`** (line 107). Definition 11.10 at `m = 1` is Definition 4.5.

```lean
def MLWEAK.BRIDGE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (a a' : B → B →₀ ℝ),
          FANCHAR.Lists χ a →
            FANCHAR.Lists χ a' →
              MLWEAK.Cnd χ ω 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') ∧
                ∀ (s : ℤ),
                  (∀ (x : ℤ × B), VIII11C.Xm χ ω 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') s x ↔ FANCONE.Xs χ ω a a' s x) ∧
                    (∀ (v : B →₀ ℝ),
                        VIII11C.Km χ ω 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') s v ↔ FANCONE.Ks χ ω a a' s v) ∧
                      ∀ (v : B →₀ ℝ),
                        VIII11C.upm χ ω (MLWEAK.Lfs χ a') s v = FANCONE.upV χ ω a' s v ∧
                          VIII11C.dnm χ ω (MLWEAK.Lfs χ a) s v = FANCONE.dnV χ ω a s v
```

Uses: [`MLWEAK.Cnd`](VERIFY-DEFINITIONS-3.md#def-mlweak-cnd), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANCONE.upV`](VERIFY-DEFINITIONS-2.md#def-fancone-upv), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII11C.Xm`](VERIFY-DEFINITIONS-3.md#def-viii11c-xm), [`FANCONE.Xs`](VERIFY-DEFINITIONS-2.md#def-fancone-xs), [`FANCONE.Ks`](VERIFY-DEFINITIONS-2.md#def-fancone-ks), [`VIII11C.Km`](VERIFY-DEFINITIONS-3.md#def-viii11c-km), [`MLWEAK.Lfs`](VERIFY-DEFINITIONS-3.md#def-mlweak-lfs), [`FANCONE.dnV`](VERIFY-DEFINITIONS-2.md#def-fancone-dnv), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.upm`](VERIFY-DEFINITIONS-3.md#def-viii11c-upm), [`VIII11C.dnm`](VERIFY-DEFINITIONS-3.md#def-viii11c-dnm).

<a id="def-mlweak-lifts"></a>
**`MLWEAK.LIFTS`** (line 127). The `m`-clusters of Section 11 at `m = 1` are the clusters.

```lean
def MLWEAK.LIFTS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ∀ (C : Set (ℤ × B)), VIII11C.MCl χ ω st 1 C ↔ ∃ (a : B → B →₀ ℝ), FANCHAR.Lists χ a ∧ C = MLWEAK.Lfs χ a
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`MLWEAK.Lfs`](VERIFY-DEFINITIONS-3.md#def-mlweak-lfs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Moallpairs.lean`

<a id="def-moallpairs-gz"></a>
**`MOALLPAIRS.Gz`** (line 22). the matrix `G(z) = (z^(E_ab) G_ab)`.

```lean
def MOALLPAIRS.Gz : {B : Type} → Matrix B B ℝ → (B → B → ℤ) → ℝ → Matrix B B ℝ :=
fun {B : Type} (G : Matrix B B ℝ) (E : B → B → ℤ) (z : ℝ) ↦ Matrix.of fun (i j : B) ↦ z ^ E i j * G i j
```

<a id="def-moallpairs-gm-prime"></a>
**`MOALLPAIRS.Gm'`** (line 25). the matrix `([E_ab]_m G_ab)` over `ℝ[m]`, with `[k]_m = S_(k-1)(m)`.

```lean
def MOALLPAIRS.Gm' : {B : Type} → Matrix B B ℝ → (B → B → ℤ) → Matrix B B (Polynomial ℝ) :=
fun {B : Type} (G : Matrix B B ℝ) (E : B → B → ℤ) ↦
  Matrix.of fun (i j : B) ↦ Polynomial.Chebyshev.S ℝ (E i j - 1) * Polynomial.C (G i j)
```

<a id="def-moallpairs-gblk"></a>
**`MOALLPAIRS.gBlk`** (line 28). the block of `g` with the rows at the places `x` and the columns at the places `y`.

```lean
def MOALLPAIRS.gBlk : {B : Type} → (ℤ × B → ℤ × B → ℝ) → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ :=
fun {B : Type} (g : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) ↦ Matrix.of fun (i j : B) ↦ g (x i) (y j)
```

<a id="def-moallpairs-mn"></a>
**`MOALLPAIRS.mn`** (line 31). the places `x^- = (t - 2, i)`.

```lean
def MOALLPAIRS.mn : {B : Type} → (B → ℤ × B) → B → ℤ × B :=
fun {B : Type} (x : B → ℤ × B) (j : B) ↦ ((x j).1 - 2, (x j).2)
```

<a id="def-moallpairs-dm"></a>
**`MOALLPAIRS.Dm`** (line 36). `c + Γ^2 - 2` for a real number `c`; for `c = z^L + z^(-L)` this is the matrix `D(m)` of Theorem D at `m = z + 1/z`.

```lean
def MOALLPAIRS.Dm : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℝ → Matrix B B ℝ :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (c : ℝ) ↦
  c • 1 + (FANPERRON.Gam M * FANPERRON.Gam M - 2 • 1)
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam).

<a id="def-moallpairs-brg"></a>
**`MOALLPAIRS.brG`** (line 39). `[k]_Γ = S_(k-1)(Γ)`: `[0]_Γ = 0`, `[1]_Γ = 1`, `[r+1]_Γ = Γ [r]_Γ - [r-1]_Γ` for every integer `r`.

```lean
def MOALLPAIRS.brG : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℤ → Matrix B B ℝ :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (k : ℤ) ↦
  (Polynomial.aeval (FANPERRON.Gam M)) (Polynomial.Chebyshev.S ℝ (k - 1))
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam).

<a id="def-moallpairs-br"></a>
**`MOALLPAIRS.br`** (line 42). `[k]_m = S_(k-1)(m)`, that is `(z^k - z^(-k)) / (z - 1/z)` at `m = z + 1/z`.

```lean
def MOALLPAIRS.br : ℤ → Polynomial ℝ :=
fun (k : ℤ) ↦ Polynomial.Chebyshev.S ℝ (k - 1)
```

<a id="def-moallpairs-dp"></a>
**`MOALLPAIRS.DP`** (line 45). `D(m) = (z^L + z^(-L)) + Γ^2 - 2` over `ℝ[m]`; `z^L + z^(-L)` is the Chebyshev polynomial `C_L(m)`.

```lean
def MOALLPAIRS.DP : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℤ → Matrix B B (Polynomial ℝ) :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (L : ℤ) ↦
  Polynomial.Chebyshev.C ℝ L • 1 + (FANPERRON.Gam M * FANPERRON.Gam M - 2 • 1).map ⇑Polynomial.C
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam).

<a id="def-moallpairs-numa"></a>
**`MOALLPAIRS.numA`** (line 48). `[k-1-L]_m [k-1]_Γ + [k-1]_m [k-3]_Γ`.

```lean
def MOALLPAIRS.numA : {B : Type} →
  [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℤ → ℤ → Matrix B B (Polynomial ℝ) :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (L k : ℤ) ↦
  MOALLPAIRS.br (k - 1 - L) • (MOALLPAIRS.brG M (k - 1)).map ⇑Polynomial.C +
    MOALLPAIRS.br (k - 1) • (MOALLPAIRS.brG M (k - 3)).map ⇑Polynomial.C
```

Uses: [`MOALLPAIRS.brG`](VERIFY-DEFINITIONS-3.md#def-moallpairs-brg), [`MOALLPAIRS.br`](VERIFY-DEFINITIONS-3.md#def-moallpairs-br).

<a id="def-moallpairs-numb"></a>
**`MOALLPAIRS.numB`** (line 51). `-([k-2-L]_m [k-1]_Γ + [k-2]_m [k-3]_Γ)`.

```lean
def MOALLPAIRS.numB : {B : Type} →
  [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℤ → ℤ → Matrix B B (Polynomial ℝ) :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (L k : ℤ) ↦
  -(MOALLPAIRS.br (k - 2 - L) • (MOALLPAIRS.brG M (k - 1)).map ⇑Polynomial.C +
      MOALLPAIRS.br (k - 2) • (MOALLPAIRS.brG M (k - 3)).map ⇑Polynomial.C)
```

Uses: [`MOALLPAIRS.brG`](VERIFY-DEFINITIONS-3.md#def-moallpairs-brg), [`MOALLPAIRS.br`](VERIFY-DEFINITIONS-3.md#def-moallpairs-br).

<a id="def-moallpairs"></a>
**`MOALLPAIRS.ι`** (line 54). the inclusion of `ℝ[m]` in the field `ℝ(m)`.

```lean
@[reducible] def MOALLPAIRS.ι : Polynomial ℝ →+* RatFunc ℝ :=
algebraMap (Polynomial ℝ) (RatFunc ℝ)
```

<a id="def-moallpairs-dr"></a>
**`MOALLPAIRS.DR`** (line 57). `D(m)` over `ℝ(m)`.

```lean
def MOALLPAIRS.DR : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℤ → Matrix B B (RatFunc ℝ) :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (L : ℤ) ↦ (MOALLPAIRS.DP M L).map ⇑MOALLPAIRS.ι
```

Uses: [`MOALLPAIRS.ι`](VERIFY-DEFINITIONS-3.md#def-moallpairs), [`MOALLPAIRS.DP`](VERIFY-DEFINITIONS-3.md#def-moallpairs-dp).

<a id="def-moallpairs-mat15"></a>
**`MOALLPAIRS.Mat15`** (line 60). the `2n x 2n` matrix `[b_CC, m b_CD + a_CD; -a_CC, b_CD]` of (15).

```lean
def MOALLPAIRS.Mat15 : {B : Type} →
  ((B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) →
    ((B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix (B ⊕ B) (B ⊕ B) (RatFunc ℝ) :=
fun {B : Type} (𝒜 ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) (a a' : B → B →₀ ℝ) ↦
  Matrix.fromBlocks (Matrix.of fun (i j : B) ↦ ℬ (a i) (a j))
    (Matrix.of fun (i j : B) ↦ RatFunc.X * ℬ (a i) (a' j) + 𝒜 (a i) (a' j)) (Matrix.of fun (i j : B) ↦ -𝒜 (a i) (a j))
    (Matrix.of fun (i j : B) ↦ ℬ (a i) (a' j))
```

<a id="def-moallpairs-msh"></a>
**`MOALLPAIRS.msh`** (line 65). The mesh matrix: `(Mesh(z) e)(x) = z e(x) + z⁻¹ e(x^+) - ∑_j Γ_ij e((t+1, j))` for `x = (t, i)`.

```lean
def MOALLPAIRS.msh : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → ℝ → (ℤ × B → ℝ) → ℤ × B → ℝ :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (z : ℝ) (e : ℤ × B → ℝ) (x : ℤ × B) ↦
  z * e x + z⁻¹ * e (x.1 + 2, x.2) - ∑ j : B, FANPLACE.Gm M x.2 j * e (x.1 + 1, j)
```

Uses: [`FANPLACE.Gm`](VERIFY-DEFINITIONS.md#def-fanplace-gm).

<a id="def-moallpairs-isk"></a>
**`MOALLPAIRS.IsK`** (line 73). `k` lists the labels `c^-`, `c` in the cluster that `a` lists: `x` is a lift of `k i` if and only if `x^+ = (t + 2, i)` is a lift of `a i`.

```lean
def MOALLPAIRS.IsK : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a k : B → B →₀ ℝ) ↦
  ∀ (i : B),
    k i ∈ F16.aPos cs ∧ ∀ (x : ℤ × B), FANPLACE.Pl χ x → (MOPOLY.At χ (k i) x ↔ MOPOLY.At χ (a i) (x.1 + 2, x.2))
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl).

<a id="def-moallpairs-labfun"></a>
**`MOALLPAIRS.LabFun`** (line 76). `e` is a function on the labels: it has one value on all lifts of a label.

```lean
def MOALLPAIRS.LabFun : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (e : ℤ × B → ℝ) ↦
  ∀ b ∈ F16.aPos cs, ∀ (x y : ℤ × B), MOPOLY.At χ b x → MOPOLY.At χ b y → e x = e y
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-moallpairs-samelab"></a>
**`MOALLPAIRS.SameLab`** (line 79). `x` and `y` are lifts of one label.

```lean
def MOALLPAIRS.SameLab : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (x y : ℤ × B) ↦
  ∃ b ∈ F16.aPos cs, MOPOLY.At χ b x ∧ MOPOLY.At χ b y
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-moallpairs-isgreen"></a>
**`MOALLPAIRS.IsGreen`** (line 83). `g` is the inverse of the mesh matrix `Mesh(z)`: a function of two labels, and for each label `y` the function `x ↦ g x y` has the image `1` at `y` and `0` at the other labels.

```lean
def MOALLPAIRS.IsGreen : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → (ℤ × B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (z : ℝ) (g : ℤ × B → ℤ × B → ℝ) ↦
  (∀ (y : ℤ × B), FANPLACE.Pl χ y → MOALLPAIRS.LabFun χ fun (x : ℤ × B) ↦ g x y) ∧
    (∀ (x : ℤ × B), FANPLACE.Pl χ x → MOALLPAIRS.LabFun χ fun (y : ℤ × B) ↦ g x y) ∧
      ∀ (x y : ℤ × B),
        FANPLACE.Pl χ x →
          FANPLACE.Pl χ y → MOALLPAIRS.msh M z (fun (x : ℤ × B) ↦ g x y) x = if MOALLPAIRS.SameLab χ x y then 1 else 0
```

Uses: [`MOALLPAIRS.msh`](VERIFY-DEFINITIONS-3.md#def-moallpairs-msh), [`MOALLPAIRS.LabFun`](VERIFY-DEFINITIONS-3.md#def-moallpairs-labfun), [`MOALLPAIRS.SameLab`](VERIFY-DEFINITIONS-3.md#def-moallpairs-samelab), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl).

<a id="def-moallpairs-az"></a>
**`MOALLPAIRS.Az`** (line 88). `1 + z^L γ`, `L = h + 2`.

```lean
def MOALLPAIRS.Az : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → Module.End ℝ (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (z : ℝ) ↦
  1 + z ^ (↑χ.order + 2) • (F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-rz"></a>
**`MOALLPAIRS.Rz`** (line 91). `R = (1 + z^L γ)⁻¹`.

```lean
def MOALLPAIRS.Rz : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ → Module.End ℝ (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (z : ℝ) ↦
  Ring.inverse (MOALLPAIRS.Az χ z)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MOALLPAIRS.Az`](VERIFY-DEFINITIONS-3.md#def-moallpairs-az).

<a id="def-moallpairs-ise"></a>
**`MOALLPAIRS.IsE`** (line 94). `e i x = z^(E_ax) G_ax` for the label `a i` and every place `x = (t, j)`: if `d_x = ∑ c_i d_(y i)` over the lifts `y i` of the labels `a i` in the window `[t - h, t + 1]`, then `e i x = z^(t + 1 - t_(y i)) c_i`.

```lean
def MOALLPAIRS.IsE : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℝ → (B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (z : ℝ) (e : B → ℤ × B → ℝ) ↦
  ∀ (x : ℤ × B),
    FANPLACE.Pl χ x →
      ∀ (y : B → ℤ × B),
        (∀ (i : B), MOPOLY.At χ (a i) (y i) ∧ x.1 - ↑χ.order ≤ (y i).1 ∧ (y i).1 ≤ x.1 + 1) →
          ∀ (c : B → ℝ),
            FANPLACE.dd χ x = ∑ i : B, c i • FANPLACE.dd χ (y i) → ∀ (i : B), e i x = z ^ (x.1 + 1 - (y i).1) * c i
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-isab"></a>
**`MOALLPAIRS.IsAB`** (line 100). The two matrices `a`, `b` of Theorem D, with rows and columns the labels: for lifts `x = (t, i)`, `y = (u, j)` of the labels `b1`, `b2` with `k = t - u` in `[1, L]`, `a = (D(m)⁻¹ ([k-1-L]_m [k-1]_Γ + [k-1]_m [k-3]_Γ))_ij` and `b = -(D(m)⁻¹ ([k-2-L]_m [k-1]_Γ + [k-2]_m [k-3]_Γ))_ij`.

```lean
def MOALLPAIRS.IsAB : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs → ((B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) → ((B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (𝒜 ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) ↦
  ∀ b1 ∈ F16.aPos cs,
    ∀ b2 ∈ F16.aPos cs,
      ∀ (x y : ℤ × B),
        MOPOLY.At χ b1 x →
          MOPOLY.At χ b2 y →
            1 ≤ x.1 - y.1 →
              x.1 - y.1 ≤ ↑χ.order + 2 →
                𝒜 b1 b2 =
                    ((MOALLPAIRS.DR M (↑χ.order + 2))⁻¹ *
                        (MOALLPAIRS.numA M (↑χ.order + 2) (x.1 - y.1)).map ⇑MOALLPAIRS.ι)
                      x.2 y.2 ∧
                  ℬ b1 b2 =
                    ((MOALLPAIRS.DR M (↑χ.order + 2))⁻¹ *
                        (MOALLPAIRS.numB M (↑χ.order + 2) (x.1 - y.1)).map ⇑MOALLPAIRS.ι)
                      x.2 y.2
```

Uses: [`MOALLPAIRS.DR`](VERIFY-DEFINITIONS-3.md#def-moallpairs-dr), [`MOALLPAIRS.ι`](VERIFY-DEFINITIONS-3.md#def-moallpairs), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MOALLPAIRS.numB`](VERIFY-DEFINITIONS-3.md#def-moallpairs-numb), [`MOALLPAIRS.numA`](VERIFY-DEFINITIONS-3.md#def-moallpairs-numa), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-qz"></a>
**`MOALLPAIRS.Qz`** (line 111). `Q(z^L) = det(1 + z^L γ)`.

```lean
def MOALLPAIRS.Qz : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℝ → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (z : ℝ) ↦
  LinearMap.det (MOALLPAIRS.Az χ z)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MOALLPAIRS.Az`](VERIFY-DEFINITIONS-3.md#def-moallpairs-az).

<a id="def-moallpairs-iseig"></a>
**`MOALLPAIRS.IsEig`** (line 114). `v` is an orthonormal basis of eigenvectors of `Γ`, with the eigenvalue `2 cos(π e/h)` for the exponent `e`.

```lean
def MOALLPAIRS.IsEig : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → ℕ) → (B → B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (e : B → ℕ) (v : B → B → ℝ) ↦
  (∀ (p q : B), ∑ i : B, v p i * v q i = if p = q then 1 else 0) ∧
    ∀ (p i : B), ∑ j : B, FANPERRON.Gam M i j * v p j = 2 * Real.cos (Real.pi * ↑(e p) / ↑χ.order) * v p i
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-stp1"></a>
**`MOALLPAIRS.StP1`** (line 118). `det(G_ab) = o(C) o(D)`, exactly `1` or `-1`.

```lean
def MOALLPAIRS.StP1 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (a a' : B → B →₀ ℝ),
    FANCHAR.Lists χ a →
      FANCHAR.Lists χ a' →
        ∀ (G : Matrix B B ℝ),
          FANCHAR.IsWindow χ a a' G → (G.det = 1 ∨ G.det = -1) ∧ G.det = ↑(FANDET.ori a * FANDET.ori a')
```

Uses: [`FANDET.ori`](VERIFY-DEFINITIONS.md#def-fandet-ori), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow).

<a id="def-moallpairs-ste"></a>
**`MOALLPAIRS.StE`** (line 122). 

```lean
def MOALLPAIRS.StE : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ (a : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        ∃ (k : B → B →₀ ℝ),
          MOALLPAIRS.IsK χ a k ∧ FANCHAR.Lists χ k ∧ ∀ (k' : B → B →₀ ℝ), MOALLPAIRS.IsK χ a k' → k' = k) ∧
    ∀ (a a' k : B → B →₀ ℝ),
      FANCHAR.Lists χ a →
        FANCHAR.Lists χ a' →
          MOALLPAIRS.IsK χ a k →
            ∀ (G G' : Matrix B B ℝ),
              FANCHAR.IsWindow χ a a' G →
                FANCHAR.IsWindow χ a' k G' →
                  (∀ (z : ℝ),
                      z ≠ 0 →
                        MOALLPAIRS.Gz G (FANCHAR.Eab χ a a') z * MOALLPAIRS.Gz G' (FANCHAR.Eab χ a' k) z =
                          -z ^ (↑χ.order + 2) • 1) ∧
                    (∀ (P Q : Polynomial ℝ),
                        MOPOLY.MoPoly χ a a' P →
                          MOPOLY.MoPoly χ a' k Q →
                            (MOALLPAIRS.Gm' G fun (i j : B) ↦ ↑χ.order + 2 - FANCHAR.Eab χ a a' i j).det =
                                Polynomial.C G.det * Q ∧
                              ∀ (j : ℕ),
                                0 < j →
                                  j < χ.order + 2 →
                                    Polynomial.eval (2 * Real.cos (Real.pi * ↑j / (↑χ.order + 2))) Q =
                                      (-(-1) ^ j) ^ Fintype.card B *
                                        Polynomial.eval (2 * Real.cos (Real.pi * ↑j / (↑χ.order + 2))) P) ∧
                      ∀ (s : Equiv.Perm B),
                        (∀ (s' : Equiv.Perm B), (∀ (j : B), G (s' j) j ≠ 0) ↔ s' = s) →
                          (∀ (s' : Equiv.Perm B), (∀ (i : B), G' (s' i) i ≠ 0) ↔ s' = s⁻¹) ∧
                            ∀ (i : B), FANCHAR.Eab χ a' k (s⁻¹ i) i = ↑χ.order + 2 - FANCHAR.Eab χ a a' i (s⁻¹ i)
```

Uses: [`MOALLPAIRS.Gm'`](VERIFY-DEFINITIONS-3.md#def-moallpairs-gm-prime), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MOALLPAIRS.Gz`](VERIFY-DEFINITIONS-3.md#def-moallpairs-gz), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`MOPOLY.MoPoly`](VERIFY-DEFINITIONS-3.md#def-mopoly-mopoly), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`MOALLPAIRS.IsK`](VERIFY-DEFINITIONS-3.md#def-moallpairs-isk), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-sta"></a>
**`MOALLPAIRS.StA`** (line 135). the functions `e_a = (z^(E_ax) G_ax)_x` solve the mesh equation with sources at `kC` only, and (4) gives the sources.

```lean
def MOALLPAIRS.StA : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (a : B → B →₀ ℝ),
    FANCHAR.Lists χ a →
      ∀ (z : ℝ),
        z ≠ 0 →
          ∃ (e : B → ℤ × B → ℝ),
            MOALLPAIRS.IsE χ a z e ∧
              (∀ (e' : B → ℤ × B → ℝ),
                  MOALLPAIRS.IsE χ a z e' → ∀ (i : B) (x : ℤ × B), FANPLACE.Pl χ x → e' i x = e i x) ∧
                (∀ (i : B), MOALLPAIRS.LabFun χ (e i)) ∧
                  (∀ (a' : B → B →₀ ℝ),
                      FANCHAR.Lists χ a' →
                        ∀ (G : Matrix B B ℝ),
                          FANCHAR.IsWindow χ a a' G →
                            ∀ (i j : B) (x : ℤ × B),
                              MOPOLY.At χ (a' j) x → e i x = MOALLPAIRS.Gz G (FANCHAR.Eab χ a a') z i j) ∧
                    (∀ (i j : B) (x : ℤ × B), MOPOLY.At χ (a j) x → e i x = if i = j then z else 0) ∧
                      ∀ (x : ℤ × B),
                        FANPLACE.Pl χ x →
                          ∀ (i : B),
                            ((∀ (j : B), ¬MOPOLY.At χ (a j) (x.1 + 2, x.2)) → MOALLPAIRS.msh M z (e i) x = 0) ∧
                              ∀ (j : B),
                                MOPOLY.At χ (a j) (x.1 + 2, x.2) →
                                  ∀ (w : B → ℤ × B),
                                    (∀ (l : B),
                                        MOPOLY.At χ (a l) (w l) ∧ x.1 + 1 - ↑χ.order ≤ (w l).1 ∧ (w l).1 ≤ x.1 + 2) →
                                      ∀ (q : B → ℝ),
                                        FANPLACE.dd χ (x.1 + 2, x.2) + FANPLACE.dd χ x =
                                            ∑ l : B, q l • FANPLACE.dd χ (w l) →
                                          q j = 0 ∧
                                            MOALLPAIRS.msh M z (e i) x =
                                              (if i = j then 1 - z ^ (↑χ.order + 2) else 0) -
                                                z ^ (x.1 + 2 - (w i).1) * q i
```

Uses: [`MOALLPAIRS.IsE`](VERIFY-DEFINITIONS-3.md#def-moallpairs-ise), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`MOALLPAIRS.msh`](VERIFY-DEFINITIONS-3.md#def-moallpairs-msh), [`MOALLPAIRS.LabFun`](VERIFY-DEFINITIONS-3.md#def-moallpairs-labfun), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`MOALLPAIRS.Gz`](VERIFY-DEFINITIONS-3.md#def-moallpairs-gz), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-stb"></a>
**`MOALLPAIRS.StB`** (line 146). the mesh matrix has exactly one inverse `g`; for every cluster `C` the blocks `g_CC` and `g_(C,kC)` are invertible; and (6), (5).

```lean
def MOALLPAIRS.StB : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  ∀ (z : ℝ),
    z ≠ 0 →
      z ^ 2 ≠ 1 →
        (∃ (g : ℤ × B → ℤ × B → ℝ),
            MOALLPAIRS.IsGreen χ z g ∧
              ∀ (g' : ℤ × B → ℤ × B → ℝ),
                MOALLPAIRS.IsGreen χ z g' → ∀ (x y : ℤ × B), FANPLACE.Pl χ x → FANPLACE.Pl χ y → g' x y = g x y) ∧
          ∀ (g : ℤ × B → ℤ × B → ℝ),
            MOALLPAIRS.IsGreen χ z g →
              ∀ (a a' : B → B →₀ ℝ),
                FANCHAR.Lists χ a →
                  FANCHAR.Lists χ a' →
                    ∀ (G : Matrix B B ℝ),
                      FANCHAR.IsWindow χ a a' G →
                        ∀ (x y : B → ℤ × B),
                          (∀ (i : B), MOPOLY.At χ (a i) (x i)) →
                            (∀ (j : B), MOPOLY.At χ (a' j) (y j)) →
                              ((MOALLPAIRS.gBlk g x x).det ≠ 0 ∧
                                  (Matrix.of fun (i j : B) ↦ z ^ (-FANCHAR.Eab χ a a' i j) * G i j) =
                                    z⁻¹ • ((MOALLPAIRS.gBlk g x x)⁻¹ * MOALLPAIRS.gBlk g x y)) ∧
                                (MOALLPAIRS.gBlk g x (MOALLPAIRS.mn x)).det ≠ 0 ∧
                                  (MOALLPAIRS.Gz G (FANCHAR.Eab χ a a') z).transpose =
                                    z •
                                      (MOALLPAIRS.gBlk g y (MOALLPAIRS.mn x) *
                                        (MOALLPAIRS.gBlk g x (MOALLPAIRS.mn x))⁻¹)
```

Uses: [`MOALLPAIRS.gBlk`](VERIFY-DEFINITIONS-3.md#def-moallpairs-gblk), [`MOALLPAIRS.IsGreen`](VERIFY-DEFINITIONS-3.md#def-moallpairs-isgreen), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`MOALLPAIRS.Gz`](VERIFY-DEFINITIONS-3.md#def-moallpairs-gz), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab), [`MOALLPAIRS.mn`](VERIFY-DEFINITIONS-3.md#def-moallpairs-mn), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow).

<a id="def-moallpairs-stc"></a>
**`MOALLPAIRS.StC`** (line 156). 

```lean
def MOALLPAIRS.StC : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ b1 ∈ F16.aPos cs,
      ∀ b2 ∈ F16.aPos cs,
        ∃ (x : ℤ × B) (y : ℤ × B), MOPOLY.At χ b1 x ∧ MOPOLY.At χ b2 y ∧ 1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ ↑χ.order + 2) ∧
    (∃ (e : B → ℕ) (v : B → B → ℝ), MOPOLY.IsExps χ e ∧ MOALLPAIRS.IsEig cs χ e v) ∧
      ∀ (z : ℝ),
        z ≠ 0 →
          z ^ 2 ≠ 1 →
            IsUnit (MOALLPAIRS.Az χ z) ∧
              (MOALLPAIRS.Dm M (z ^ (↑χ.order + 2) + z ^ (-(↑χ.order + 2)))).det ≠ 0 ∧
                ∀ (g : ℤ × B → ℤ × B → ℝ),
                  MOALLPAIRS.IsGreen χ z g →
                    (∀ (ω : B → B →₀ ℝ),
                        F74.IsFundamentalWeights M ω →
                          (∀ (x y : ℤ × B),
                              FANPLACE.Pl χ x →
                                FANPLACE.Pl χ y →
                                  1 ≤ x.1 - y.1 →
                                    x.1 - y.1 ≤ ↑χ.order + 2 →
                                      g x y =
                                        z ^ (x.1 - y.1 - 1) *
                                          FANPLACE.ip M ((MOALLPAIRS.Rz χ z) (FANPLACE.dd χ x))
                                            (FANPLACE.ll χ ω (y.1 + 2, y.2))) ∧
                            (∀ (x y : ℤ × B),
                                FANPLACE.Pl χ x →
                                  FANPLACE.Pl χ y →
                                    0 ≤ y.1 - x.1 →
                                      y.1 - x.1 ≤ ↑χ.order + 2 - 1 →
                                        g x y =
                                          -z ^ (↑χ.order + 2 - 1 + x.1 - y.1) *
                                            FANPLACE.ip M ((MOALLPAIRS.Rz χ z) (FANPLACE.dd χ x)) (FANPLACE.ll χ ω y)) ∧
                              ∀ (a : B → B →₀ ℝ),
                                FANCHAR.Lists χ a →
                                  ∀ (i j : B) (x y : ℤ × B),
                                    MOPOLY.At χ (a i) x →
                                      MOPOLY.At χ (a j) y →
                                        0 < x.1 - y.1 →
                                          x.1 - y.1 ≤ ↑χ.order + 2 - 1 →
                                            g x y =
                                              -z ^ (↑χ.order + 2 - 1 + x.1 - y.1) *
                                                FANPLACE.ip M ((MOALLPAIRS.Rz χ z) (FANPLACE.dd χ x))
                                                  (FANPLACE.ll χ ω y)) ∧
                      (∀ (x y : ℤ × B),
                          FANPLACE.Pl χ x →
                            FANPLACE.Pl χ y →
                              1 ≤ x.1 - y.1 →
                                x.1 - y.1 ≤ ↑χ.order + 2 →
                                  g x y =
                                    z ^ (x.1 - y.1 - 1 - (↑χ.order + 2)) *
                                        ((MOALLPAIRS.Dm M (z ^ (↑χ.order + 2) + z ^ (-(↑χ.order + 2))))⁻¹ *
                                            MOALLPAIRS.brG M (x.1 - y.1 - 1))
                                          x.2 y.2 +
                                      z ^ (x.1 - y.1 - 1) *
                                        ((MOALLPAIRS.Dm M (z ^ (↑χ.order + 2) + z ^ (-(↑χ.order + 2))))⁻¹ *
                                            MOALLPAIRS.brG M (x.1 - y.1 - 3))
                                          x.2 y.2) ∧
                        (∀ (e : B → ℕ) (v : B → B → ℝ),
                            MOPOLY.IsExps χ e →
                              MOALLPAIRS.IsEig cs χ e v →
                                ∀ (x y : ℤ × B),
                                  FANPLACE.Pl χ x →
                                    FANPLACE.Pl χ y →
                                      1 ≤ x.1 - y.1 →
                                        x.1 - y.1 ≤ ↑χ.order + 2 →
                                          g x y =
                                            ∑ p : B,
                                              v p x.2 * v p y.2 *
                                                  (z ^ (x.1 - y.1 - 1) *
                                                      (Real.sin (↑(x.1 - y.1 - 1) * (Real.pi * ↑(e p) / ↑χ.order)) /
                                                        Real.sin (Real.pi * ↑(e p) / ↑χ.order)) +
                                                    z ^ (x.1 - y.1 - 1 + (↑χ.order + 2)) *
                                                      (Real.sin (↑(x.1 - y.1 - 3) * (Real.pi * ↑(e p) / ↑χ.order)) /
                                                        Real.sin (Real.pi * ↑(e p) / ↑χ.order))) /
                                                (1 +
                                                    2 * z ^ (↑χ.order + 2) *
                                                      Real.cos (2 * Real.pi * ↑(e p) / ↑χ.order) +
                                                  z ^ (2 * (↑χ.order + 2)))) ∧
                          MOALLPAIRS.Qz cs χ z ≠ 0 ∧
                            MOALLPAIRS.Qz cs χ z⁻¹ =
                                (-1) ^ Fintype.card B * (z ^ (-(↑χ.order + 2))) ^ Fintype.card B *
                                  MOALLPAIRS.Qz cs χ z ∧
                              ∀ (a : B → B →₀ ℝ),
                                FANCHAR.Lists χ a →
                                  ∀ (x : B → ℤ × B),
                                    (∀ (i : B), MOPOLY.At χ (a i) (x i)) →
                                      (MOALLPAIRS.gBlk g x x).det =
                                          (-1) ^ Fintype.card B * (z ^ (↑χ.order + 2 - 1)) ^ Fintype.card B /
                                            MOALLPAIRS.Qz cs χ z ∧
                                        (∀ (g' : ℤ × B → ℤ × B → ℝ),
                                            MOALLPAIRS.IsGreen χ z⁻¹ g' →
                                              (MOALLPAIRS.gBlk g' x x).det =
                                                z ^ Fintype.card B / MOALLPAIRS.Qz cs χ z) ∧
                                          ∀ (e : B → ℤ × B → ℝ),
                                            MOALLPAIRS.IsE χ a z e →
                                              (Matrix.of fun (j i : B) ↦ MOALLPAIRS.msh M z (e i) (MOALLPAIRS.mn x j)) =
                                                  z • (MOALLPAIRS.gBlk g x (MOALLPAIRS.mn x))⁻¹ ∧
                                                (Matrix.of fun (j i : B) ↦
                                                      MOALLPAIRS.msh M z (e i) (MOALLPAIRS.mn x j)).det =
                                                  MOALLPAIRS.Qz cs χ z
```

Uses: [`MOALLPAIRS.Rz`](VERIFY-DEFINITIONS-3.md#def-moallpairs-rz), [`MOALLPAIRS.gBlk`](VERIFY-DEFINITIONS-3.md#def-moallpairs-gblk), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`MOALLPAIRS.IsE`](VERIFY-DEFINITIONS-3.md#def-moallpairs-ise), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`MOALLPAIRS.Dm`](VERIFY-DEFINITIONS-3.md#def-moallpairs-dm), [`MOALLPAIRS.IsGreen`](VERIFY-DEFINITIONS-3.md#def-moallpairs-isgreen), [`MOALLPAIRS.msh`](VERIFY-DEFINITIONS-3.md#def-moallpairs-msh), [`MOPOLY.IsExps`](VERIFY-DEFINITIONS-3.md#def-mopoly-isexps), [`MOPOLY.At`](VERIFY-DEFINITIONS-3.md#def-mopoly-at), [`MOALLPAIRS.brG`](VERIFY-DEFINITIONS-3.md#def-moallpairs-brg), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`MOALLPAIRS.Qz`](VERIFY-DEFINITIONS-3.md#def-moallpairs-qz), [`MOALLPAIRS.IsEig`](VERIFY-DEFINITIONS-3.md#def-moallpairs-iseig), [`MOALLPAIRS.mn`](VERIFY-DEFINITIONS-3.md#def-moallpairs-mn), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`MOALLPAIRS.Az`](VERIFY-DEFINITIONS-3.md#def-moallpairs-az), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-moallpairs-std"></a>
**`MOALLPAIRS.StD`** (line 185). 

```lean
def MOALLPAIRS.StD : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∃ (𝒜 : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) (ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ),
      MOALLPAIRS.IsAB χ 𝒜 ℬ ∧
        ∀ (𝒜' ℬ' : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ),
          MOALLPAIRS.IsAB χ 𝒜' ℬ' → ∀ b1 ∈ F16.aPos cs, ∀ b2 ∈ F16.aPos cs, 𝒜' b1 b2 = 𝒜 b1 b2 ∧ ℬ' b1 b2 = ℬ b1 b2) ∧
    (MOALLPAIRS.DR M (↑χ.order + 2)).det ≠ 0 ∧
      (∀ (𝒜 ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ),
          MOALLPAIRS.IsAB χ 𝒜 ℬ →
            ∀ (a a' : B → B →₀ ℝ),
              FANCHAR.Lists χ a →
                FANCHAR.Lists χ a' →
                  ∀ (P : Polynomial ℝ),
                    MOPOLY.MoPoly χ a a' P →
                      MOALLPAIRS.ι P =
                        MOALLPAIRS.ι (Polynomial.C ((-1) ^ Fintype.card B * ↑(FANDET.ori a * FANDET.ori a'))) *
                            (MOALLPAIRS.DR M (↑χ.order + 2)).det *
                          (MOALLPAIRS.Mat15 𝒜 ℬ a a').det) ∧
        (∃ (e : B → ℕ), MOPOLY.IsExps χ e) ∧
          ∀ (e : B → ℕ),
            MOPOLY.IsExps χ e →
              (MOALLPAIRS.DP M (↑χ.order + 2)).det =
                ∏ i : B,
                  (Polynomial.Chebyshev.C ℝ (↑χ.order + 2) +
                    Polynomial.C (2 * Real.cos (2 * Real.pi * ↑(e i) / ↑χ.order)))
```

Uses: [`MOALLPAIRS.IsAB`](VERIFY-DEFINITIONS-3.md#def-moallpairs-isab), [`MOALLPAIRS.DR`](VERIFY-DEFINITIONS-3.md#def-moallpairs-dr), [`MOALLPAIRS.ι`](VERIFY-DEFINITIONS-3.md#def-moallpairs), [`MOALLPAIRS.Mat15`](VERIFY-DEFINITIONS-3.md#def-moallpairs-mat15), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANDET.ori`](VERIFY-DEFINITIONS.md#def-fandet-ori), [`MOPOLY.IsExps`](VERIFY-DEFINITIONS-3.md#def-mopoly-isexps), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MOPOLY.MoPoly`](VERIFY-DEFINITIONS-3.md#def-mopoly-mopoly), [`MOALLPAIRS.DP`](VERIFY-DEFINITIONS-3.md#def-moallpairs-dp), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Moorders.lean`

<a id="def-moorders-psi"></a>
**`MOORDERS.Psi`** (line 18). the minimal polynomial over the rationals of `2 cos (2 π / q)`, with real coefficients.

```lean
def MOORDERS.Psi : ℕ → Polynomial ℝ :=
fun (q : ℕ) ↦ Polynomial.map (algebraMap ℚ ℝ) (minpoly ℚ (2 * Real.cos (2 * Real.pi / ↑q)))
```

<a id="def-moorders-inrange"></a>
**`MOORDERS.InRange`** (line 21). the range of the orders for the Coxeter number `h`.

```lean
def MOORDERS.InRange : ℕ → ℕ → Prop :=
fun (h q : ℕ) ↦ Odd q ∧ q ≤ h + 1 ∨ Even q ∧ q ≤ 2 * h + 2
```

<a id="def-moorders-dividessome"></a>
**`MOORDERS.DividesSome`** (line 24). `Q` divides the polynomial `det(m - Mo)` of some pair of clusters.

```lean
def MOORDERS.DividesSome : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Polynomial ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (Q : Polynomial ℝ) ↦
  ∃ (a : B → B →₀ ℝ) (a' : B → B →₀ ℝ) (P : Polynomial ℝ),
    FANCHAR.Lists χ a ∧ FANCHAR.Lists χ a' ∧ MOPOLY.MoPoly χ a a' P ∧ Q ∣ P
```

Uses: [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`MOPOLY.MoPoly`](VERIFY-DEFINITIONS-3.md#def-mopoly-mopoly).

## File `Library/Steps/Mopoly.lean`

<a id="def-mopoly-at"></a>
**`MOPOLY.At`** (line 31). The place `x` is a lift of the label `b`: for some `m`, `x` has the time of the lift number `m` of `b` and `d_x = c_0 (-c_1 c_0)^m b`.

```lean
def MOPOLY.At : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) (x : ℤ × B) ↦
  FANPLACE.Pl χ x ∧
    ∃ (m : ℤ),
      x.1 = FANCHAR.time χ b m ∧
        FANPLACE.dd χ x = ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m b)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-mopoly-mopoly"></a>
**`MOPOLY.MoPoly`** (line 35). `P` is the polynomial `det(m - Mo)` of the pair of clusters that `a` and `a'` list, `Mo = Up + Dn`.

```lean
def MOPOLY.MoPoly : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Polynomial ℝ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (P : Polynomial ℝ) ↦
  ∀ (G : Matrix B B ℝ),
    FANCHAR.IsWindow χ a a' G →
      ∀ (U D : Module.End ℝ ↥(FANCHAR.cutSeq χ a a' G)),
        FANCHAR.IsUp χ a a' G U →
          FANCHAR.IsDn χ a a' G D → ∀ (m : ℝ), LinearMap.det (m • 1 - (U + D)) = Polynomial.eval m P
```

Uses: [`FANCHAR.instAddCommGroupHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instaddcommgrouphh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.cutSeq`](VERIFY-DEFINITIONS-2.md#def-fanchar-cutseq), [`FANCHAR.IsUp`](VERIFY-DEFINITIONS-2.md#def-fanchar-isup), [`FANCHAR.IsWindow`](VERIFY-DEFINITIONS-2.md#def-fanchar-iswindow), [`FANCHAR.HH`](VERIFY-DEFINITIONS-2.md#def-fanchar-hh), [`FANCHAR.IsDn`](VERIFY-DEFINITIONS-2.md#def-fanchar-isdn), [`FANCHAR.instModuleRealHH`](VERIFY-DEFINITIONS-2.md#def-fanchar-instmodulerealhh).

<a id="def-mopoly-isexps"></a>
**`MOPOLY.IsExps`** (line 52). `e` lists the exponents of `W` with multiplicity: the eigenvalues of `γ = c_0 c_1` are the numbers `exp(2πi/h)^(e_i)` with `1 ≤ e_i ≤ h - 1`.

```lean
def MOPOLY.IsExps : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℕ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (e : B → ℕ) ↦
  (∀ (i : B), 1 ≤ e i ∧ e i < χ.order) ∧
    Polynomial.map (algebraMap ℝ ℂ) ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)).charpoly =
      ∏ i : B, (Polynomial.X - Polynomial.C (Complex.exp (2 * ↑Real.pi * Complex.I / ↑χ.order) ^ e i))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/N3mixed.lean`

<a id="def-n3mixed-jv"></a>
**`N3Mixed.jv`** (line 1941). a vertex of `CPF(W)` as a vertex of colour 1.

```lean
def N3Mixed.jv : {B : Type} → F16.CPFVtx B → FUSS.FussVtx B :=
fun {B : Type} (v : F16.CPFVtx B) ↦ { root := v.root, colour := 1, pt := v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

## File `Library/Steps/Ncstat.lean`

<a id="def-nccount-isreflin"></a>
**`NCCount.IsReflIn`** (line 16). `g` is the orthogonal reflection in the hyperplane orthogonal to `a`.

```lean
def NCCount.IsReflIn.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → V → (V ≃ₗᵢ[ℝ] V) → Prop :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : V) (g : V ≃ₗᵢ[ℝ] V) ↦
  a ≠ 0 ∧ ∀ (x : V), g x = x - (2 * inner ℝ a x / inner ℝ a a) • a
```

<a id="def-nccount-isrefl"></a>
**`NCCount.IsRefl`** (line 19). 

```lean
def NCCount.IsRefl.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (V ≃ₗᵢ[ℝ] V) → Prop :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : V ≃ₗᵢ[ℝ] V) ↦ ∃ (a : V), NCCount.IsReflIn a g
```

Uses: [`NCCount.IsReflIn`](VERIFY-DEFINITIONS-3.md#def-nccount-isreflin).

<a id="def-nccount-isfinirrrefl"></a>
**`NCCount.IsFinIrrRefl`** (line 21). Finite irreducible real reflection group.

```lean
structure NCCount.IsFinIrrRefl.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop
number of parameters: 4
fields:
  NCCount.IsFinIrrRefl.fin : Finite ↥W
  NCCount.IsFinIrrRefl.gen : Subgroup.closure {g : V ≃ₗᵢ[ℝ] V | g ∈ W ∧ NCCount.IsRefl g} = W
  NCCount.IsFinIrrRefl.nontriv : Nontrivial V
  NCCount.IsFinIrrRefl.irr : ∀ (E : Submodule ℝ V), (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤
constructor:
  NCCount.IsFinIrrRefl.mk.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Subgroup (V ≃ₗᵢ[ℝ] V)} (fin : Finite ↥W)
    (gen : Subgroup.closure {g : V ≃ₗᵢ[ℝ] V | g ∈ W ∧ NCCount.IsRefl g} = W) (nontriv : Nontrivial V)
    (irr : ∀ (E : Submodule ℝ V), (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤) : NCCount.IsFinIrrRefl W
```

Uses: [`NCCount.IsRefl`](VERIFY-DEFINITIONS-3.md#def-nccount-isrefl).

<a id="def-nccount-iscoxeterelt"></a>
**`NCCount.IsCoxeterElt`** (line 28). Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`.

```lean
def NCCount.IsCoxeterElt.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → Prop :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : ↥W) ↦
  ∃ (α : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (s : Fin (Module.finrank ℝ V) → ↥W),
    (∀ (i : Fin (Module.finrank ℝ V)), ‖α i‖ = 1) ∧
      (∀ (i : Fin (Module.finrank ℝ V)), NCCount.IsReflIn (α i) ↑(s i)) ∧
        (∀ (i j : Fin (Module.finrank ℝ V)),
            i ≠ j → inner ℝ (α i) (α j) = -Real.cos (Real.pi / ↑(orderOf (s i * s j)))) ∧
          Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod
```

Uses: [`NCCount.IsReflIn`](VERIFY-DEFINITIONS-3.md#def-nccount-isreflin).

<a id="def-nccount-reflen"></a>
**`NCCount.refLen`** (line 37). Reflection length.

```lean
def NCCount.refLen.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → ℕ :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : ↥W) ↦
  sInf {k : ℕ | ∃ (l : List ↥W), l.length = k ∧ (∀ t ∈ l, NCCount.IsRefl ↑t) ∧ l.prod = g}
```

Uses: [`NCCount.IsRefl`](VERIFY-DEFINITIONS-3.md#def-nccount-isrefl).

<a id="def-nccount-revprod"></a>
**`NCCount.revProd`** (line 41). `y_(M-1) ... y_0`.

```lean
def NCCount.revProd.{u_2} : {G : Type u_2} → [Group G] → {M : ℕ} → (Fin M → G) → G :=
fun {G : Type u_2} [Group G] {M : ℕ} (y : Fin M → G) ↦ (List.ofFn y).reverse.prod
```

<a id="def-nccount-coset"></a>
**`NCCount.coset`** (line 44). The coset `u W_X`, `X = Fix x`.

```lean
def NCCount.coset.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → ↥W → Set ↥W :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (u x : ↥W) ↦
  {g : ↥W | ∃ (t : ↥W), (∀ (v : V), ↑x v = v → ↑t v = v) ∧ g = u * t}
```

<a id="def-nccount-prep"></a>
**`NCCount.PreP`** (line 47). 

```lean
@[reducible] def NCCount.PreP.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → Subgroup (V ≃ₗᵢ[ℝ] V) → ℕ → Type u_1 :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (M : ℕ) ↦
  Set ↥W × (Fin M → ↥W)
```

<a id="def-nccount-park"></a>
**`NCCount.Park`** (line 49). Fuss noncrossing parking functions of parameter `M` for the Coxeter element `c`.

```lean
def NCCount.Park.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → (M : ℕ) → Set (NCCount.PreP W M) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : ↥W) (M : ℕ) ↦
  {a : NCCount.PreP W M |
    (∃ (u : ↥W), a.1 = NCCount.coset W u ((NCCount.revProd a.2)⁻¹ * c)) ∧
      NCCount.refLen W ((NCCount.revProd a.2)⁻¹ * c) + ∑ i : Fin M, NCCount.refLen W (a.2 i) = Module.finrank ℝ V}
```

Uses: [`NCCount.refLen`](VERIFY-DEFINITIONS-3.md#def-nccount-reflen), [`NCCount.revProd`](VERIFY-DEFINITIONS-3.md#def-nccount-revprod), [`NCCount.PreP`](VERIFY-DEFINITIONS-3.md#def-nccount-prep), [`NCCount.coset`](VERIFY-DEFINITIONS-3.md#def-nccount-coset).

<a id="def-nccount-rho"></a>
**`NCCount.rho`** (line 54). The rotation.

```lean
def NCCount.rho.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] →
      (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → {m : ℕ} → NCCount.PreP W (m + 1) → NCCount.PreP W (m + 1) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : ↥W) {m : ℕ}
    (a : NCCount.PreP W (m + 1)) ↦
  ({g : ↥W | ∃ t ∈ a.1, g = t * (a.2 0)⁻¹}, Fin.snoc (Fin.tail a.2) (c * a.2 0 * c⁻¹))
```

Uses: [`NCCount.PreP`](VERIFY-DEFINITIONS-3.md#def-nccount-prep).

<a id="def-nccount-act"></a>
**`NCCount.act`** (line 58). The action of `W`.

```lean
def NCCount.act.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] →
      (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → {M : ℕ} → NCCount.PreP W M → NCCount.PreP W M :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (w : ↥W) {M : ℕ}
    (a : NCCount.PreP W M) ↦
  ({g : ↥W | ∃ t ∈ a.1, g = w * t}, a.2)
```

Uses: [`NCCount.PreP`](VERIFY-DEFINITIONS-3.md#def-nccount-prep).

<a id="def-nccount-cx"></a>
**`NCCount.cx`** (line 61). `w` on the complexification.

```lean
def NCCount.cx.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → Module.End ℂ (TensorProduct ℝ ℂ V) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (w : ↥W) ↦
  LinearMap.baseChange ℂ ↑(↑w).toLinearEquiv
```

<a id="def-nccount-theta"></a>
**`NCCount.theta`** (line 65). `exp(2 π i / (M h))`.

```lean
def NCCount.theta : ℕ → ℕ → ℂ :=
fun (M h : ℕ) ↦ Complex.exp (2 * ↑Real.pi * Complex.I / (↑M * ↑h))
```

<a id="def-nccount-eigene"></a>
**`NCCount.eigenE`** (line 68). 

```lean
def NCCount.eigenE.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] →
      (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → ↥W → ℕ → ℕ → Submodule ℂ (TensorProduct ℝ ℂ V) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c w : ↥W) (M v : ℕ) ↦
  LinearMap.ker (NCCount.cx W w - NCCount.theta M (orderOf c) ^ v • 1)
```

Uses: [`NCCount.cx`](VERIFY-DEFINITIONS-3.md#def-nccount-cx), [`NCCount.theta`](VERIFY-DEFINITIONS-3.md#def-nccount-theta).

## File `Library/Steps/O2a.lean`

<a id="def-p1od3-wallr"></a>
**`P1OD3.wallR`** (line 21). a positive root orthogonal to `y(b)` for every `b ∈ C`, `b ≠ a` (chosen; unique by Section 2.3).

```lean
def P1OD3.wallR.{u_1} : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → {α : Type u_1} → CoxeterSystem M W → (α → B →₀ ℝ) → Finset α → α → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {α : Type u_1} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α)
    (k : α) ↦
  Classical.epsilon fun (r : B →₀ ℝ) ↦
    r ∈ F16.positiveRoots cs ∧ ∀ a ∈ C, a ≠ k → ((F16.CoxeterMatrix.geometricForm M) r) (y a) = 0
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1od3-wallsign"></a>
**`P1OD3.wallSign`** (line 28). the sign of `(r^y_C(a), y(a))`, which is not `0`.

```lean
def P1OD3.wallSign.{u_1} : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {α : Type u_1} → CoxeterSystem M W → (α → B →₀ ℝ) → Finset α → α → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {α : Type u_1} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α)
    (k : α) ↦
  if 0 < ((F16.CoxeterMatrix.geometricForm M) (P1OD3.wallR cs y C k)) (y k) then 1 else -1
```

Uses: [`P1OD3.wallR`](VERIFY-DEFINITIONS-3.md#def-p1od3-wallr), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-p1od3-isnegroot"></a>
**`P1OD3.IsNegRoot`** (line 32). 

```lean
def P1OD3.IsNegRoot : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v : B →₀ ℝ) ↦ -v ∈ F16.positiveRoots cs
```

Uses: [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1od3-phiy"></a>
**`P1OD3.PhiY`** (line 34). `Φ^{y,+}_f`: the positive roots orthogonal to `y(a)` for all `a ∈ f`.

```lean
def P1OD3.PhiY : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ((B →₀ ℝ) → B →₀ ℝ) → Finset (B →₀ ℝ) → Set (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ)
    (f : Finset (B →₀ ℝ)) ↦
  {r : B →₀ ℝ | r ∈ F16.positiveRoots cs ∧ ∀ a ∈ f, ((F16.CoxeterMatrix.geometricForm M) r) (y a) = 0}
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1od3-piy"></a>
**`P1OD3.PiY`** (line 38). `Π^y_f`: the simple roots of `Φ^{y,+}_f`, the elements that are not a nonnegative combination of other elements.

```lean
def P1OD3.PiY : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ((B →₀ ℝ) → B →₀ ℝ) → Finset (B →₀ ℝ) → Set (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ)
    (f : Finset (B →₀ ℝ)) ↦
  {r : B →₀ ℝ |
    r ∈ P1OD3.PhiY cs y f ∧
      ¬∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
          ↑s ⊆ P1OD3.PhiY cs y f \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}
```

Uses: [`P1OD3.PhiY`](VERIFY-DEFINITIONS-3.md#def-p1od3-phiy).

## File `Library/Steps/Oc.lean`

<a id="def-paper53-supportedchains"></a>
**`Paper53.supportedChains`** (line 24). Rational chains with support in the indicated finite set of faces.

```lean
def Paper53.supportedChains : {I : Type} → Finset I → Submodule ℚ (I → ℚ) :=
fun {I : Type} (s : Finset I) ↦
  { carrier := {x : I → ℚ | ∀ i ∉ s, x i = 0}, add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
```

<a id="def-paper53-label"></a>
**`Paper53.Label`** (line 62). 

```lean
@[reducible] def Paper53.Label : Type → Type :=
fun (B : Type) ↦ (B →₀ ℝ) × ℕ
```

<a id="def-paper53-face"></a>
**`Paper53.Face`** (line 63). 

```lean
@[reducible] def Paper53.Face : Type → Type :=
fun (B : Type) ↦ Finset (FUSS.FussVtx B)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-paper53-chain"></a>
**`Paper53.Chain`** (line 64). 

```lean
@[reducible] def Paper53.Chain : Type → Type :=
fun (B : Type) ↦ Paper53.Face B → ℚ
```

Uses: [`Paper53.Face`](VERIFY-DEFINITIONS-3.md#def-paper53-face).

<a id="def-paper53-wordorder"></a>
**`Paper53.wordOrder`** (line 93). Word positions, with any fixed order for the ties.

```lean
def Paper53.wordOrder : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Paper53.Label B → ℕ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ⋯.choose
```

Uses: [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`Paper53.Label`](VERIFY-DEFINITIONS-3.md#def-paper53-label).

<a id="def-paper53-parkingcomplex"></a>
**`Paper53.parkingComplex`** (line 99). The parking faces `[f,z]`, with the positive-label restriction when requested.

```lean
def Paper53.parkingComplex : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Bool → Finset (Paper53.Face B) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (positive : Bool) ↦
  if positive = true then P1T51B.cpfPos cs χ m else P1OF.cpfL cs χ m
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`Paper53.Face`](VERIFY-DEFINITIONS-3.md#def-paper53-face), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T51B.cpfPos`](VERIFY-DEFINITIONS-3.md#def-p1t51b-cpfpos).

<a id="def-paper53-boundary"></a>
**`Paper53.boundary`** (line 180). The augmented boundary uses the word order to orient every face.

```lean
def Paper53.boundary : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Paper53.Chain B →ₗ[ℚ] Paper53.Chain B :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  { toFun := P1HOM.bdCh cs χ m (Paper53.wordOrder cs χ m), map_add' := ⋯, map_smul' := ⋯ }
```

Uses: [`P1HOM.bdCh`](VERIFY-DEFINITIONS-3.md#def-p1hom-bdch), [`Paper53.Face`](VERIFY-DEFINITIONS-3.md#def-paper53-face), [`Paper53.wordOrder`](VERIFY-DEFINITIONS-3.md#def-paper53-wordorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`Paper53.Chain`](VERIFY-DEFINITIONS-3.md#def-paper53-chain).

## File `Library/Steps/P1appa.lean`

<a id="def-p1appa-lamb"></a>
**`P1APPA.lamb`** (line 24). `λ` on the labels (`m = 1`: the labels are the almost positive roots).

```lean
def P1APPA.lamb : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦ TWU.lamV χ
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`TWU.lamV`](VERIFY-DEFINITIONS.md#def-twu-lamv).

<a id="def-p1appa-tk"></a>
**`P1APPA.tK`** (line 27). `t_K`: the involution of the labels that fixes `-Π_J` and is `c_K` on the other labels (`J` colour `true`, `K` colour `false`).

```lean
def P1APPA.tK : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  F49.tauC χ false
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc).

<a id="def-p1appa-isclu"></a>
**`P1APPA.IsClu`** (line 30). A cluster: a face of the cluster complex `Δ = gammaC χ` with `n` labels.

```lean
def P1APPA.IsClu : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (C : Finset (B →₀ ℝ)) ↦
  C ∈ F16.gammaC χ ∧ C.card = Fintype.card B
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac).

<a id="def-p1appa-g"></a>
**`P1APPA.g`** (line 33). The wall root `g(C, a)`.

```lean
def P1APPA.g : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (C : Finset (B →₀ ℝ))
    (a : B →₀ ℝ) ↦
  P1OD3.wallR cs (P1APPA.lamb χ) C a
```

Uses: [`P1OD3.wallR`](VERIFY-DEFINITIONS-3.md#def-p1od3-wallr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb).

<a id="def-p1appa-e"></a>
**`P1APPA.e`** (line 36). `e_C(a) ∈ {1, -1}`: the sign of `(g(C, a), λ(a))`.

```lean
def P1APPA.e : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → (B →₀ ℝ) → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (C : Finset (B →₀ ℝ))
    (a : B →₀ ℝ) ↦
  P1OD3.wallSign cs (P1APPA.lamb χ) C a
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OD3.wallSign`](VERIFY-DEFINITIONS-3.md#def-p1od3-wallsign), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb).

<a id="def-p1appa-before"></a>
**`P1APPA.Before`** (line 39). `C ∖ a = C' ∖ a'`, `e_C(a) = -1` and `e_{C'}(a') = 1`.

```lean
def P1APPA.Before : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (C C' : Finset (B →₀ ℝ)) ↦
  P1APPA.IsClu χ C ∧
    P1APPA.IsClu χ C' ∧
      C ≠ C' ∧ ∃ a ∈ C, ∃ a' ∈ C', C.erase a = C'.erase a' ∧ P1APPA.e cs χ C a = -1 ∧ P1APPA.e cs χ C' a' = 1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu), [`P1APPA.e`](VERIFY-DEFINITIONS-3.md#def-p1appa-e).

<a id="def-p1appa-tset"></a>
**`P1APPA.tset`** (line 64). `t(C, z) = {a ∈ C : e_C(a) = 1 or z g(C, a) ∈ -Φ⁺}`.

```lean
def P1APPA.tset : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → W → Finset (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (C : Finset (B →₀ ℝ))
    (z : W) ↦
  {a ∈ C |
    P1APPA.e cs χ C a = 1 ∨ P1OD3.IsNegRoot cs (((F16.CoxeterSystem.geometricRepresentation cs) z) (P1APPA.g cs χ C a))}
```

Uses: [`P1APPA.g`](VERIFY-DEFINITIONS-3.md#def-p1appa-g), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1APPA.e`](VERIFY-DEFINITIONS-3.md#def-p1appa-e), [`P1OD3.IsNegRoot`](VERIFY-DEFINITIONS-3.md#def-p1od3-isnegroot).

<a id="def-p1appa-d1"></a>
**`P1APPA.D1`** (line 93). `D_1(C) = {a ∈ C : e_C(a) = 1}`.

```lean
def P1APPA.D1 : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → Finset (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (C : Finset (B →₀ ℝ)) ↦
  {a ∈ C | P1APPA.e cs χ C a = 1}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1APPA.e`](VERIFY-DEFINITIONS-3.md#def-p1appa-e).

<a id="def-p1appa-d1p"></a>
**`P1APPA.D1p`** (line 97). `D_1⁺(C) = {a ∈ C : e_{t_K C}(t_K a) = -1}`.

```lean
def P1APPA.D1p : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → Finset (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (C : Finset (B →₀ ℝ)) ↦
  {a ∈ C | P1APPA.e cs χ (Finset.image (P1APPA.tK χ) C) (P1APPA.tK χ a) = -1}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1APPA.e`](VERIFY-DEFINITIONS-3.md#def-p1appa-e), [`P1APPA.tK`](VERIFY-DEFINITIONS-3.md#def-p1appa-tk).

## File `Library/Steps/P1b.lean`

<a id="def-p1b-cpfjv"></a>
**`P1B.cpfJV`** (line 15). The complex of cluster parking functions of [1]: the pairs `(f, v W_f̄)`, `f` a face of JV's complex, `f̄ = (∏ f)⁻¹ c`, `v ∈ W`.

```lean
def P1B.cpfJV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [DecidableEq B] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Set (Finset (B →₀ ℝ) × Set W) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  {x : Finset (B →₀ ℝ) × Set W |
    ∃ f ∈ F48.gammaJV χ,
      ∃ (v : W), x = (f, PRINTBR.coset v (PRINTBR.ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))}
```

Uses: [`PRINTBR.ncPar`](VERIFY-DEFINITIONS-3.md#def-printbr-ncpar), [`F48.gammaJV`](VERIFY-DEFINITIONS-2.md#def-f48-gammajv), [`PRINTBR.coset`](VERIFY-DEFINITIONS-3.md#def-printbr-coset), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F48.jvProd`](VERIFY-DEFINITIONS-2.md#def-f48-jvprod).

<a id="def-p1b-lejv"></a>
**`P1B.LeJV`** (line 22). The face order of [1]'s complex: `x` is a face of `y` if `f_x ⊆ f_y` and `v_y W_y ⊆ v_x W_x`.

```lean
def P1B.LeJV : {B W : Type} → Finset (B →₀ ℝ) × Set W → Finset (B →₀ ℝ) × Set W → Prop :=
fun {B W : Type} (x y : Finset (B →₀ ℝ) × Set W) ↦ x.1 ⊆ y.1 ∧ y.2 ⊆ x.2
```

## File `Library/Steps/P1blk.lean`

<a id="def-p1blk-dpos"></a>
**`P1BLK.Dpos`** (line 28). `H⁻¹ D'(HC)`: the labels of `C` whose half-step lies in `D'(HC)`, `D'` taken in the exchanged colouring with the label order `ρ'`.

```lean
def P1BLK.Dpos : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) ↦
  {a ∈ C | P1T51B.H χ m a ∈ P1OF.Dset (P1T51B.swapC χ) m ρ' (Finset.image (P1T51B.H χ m) C)}
```

Uses: [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1T51B.H`](VERIFY-DEFINITIONS-3.md#def-p1t51b-h), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset).

## File `Library/Steps/P1c.lean`

<a id="def-p1c-swapc"></a>
**`P1C.swapC`** (line 21). The bicolouring with the two colours exchanged: its black class (colour `true`) is the white class of `χ`.

```lean
def P1C.swapC : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Bicolouring cs :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  { colour := fun (i : B) ↦ !χ.colour i, comm := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1c-rtr"></a>
**`P1C.rtr`** (line 34). The right translate `C g := {y g : y ∈ C}` of a set `C ⊆ W` by `g ∈ W`.

```lean
def P1C.rtr : {W : Type} → [Group W] → Set W → W → Set W :=
fun {W : Type} [Group W] (C : Set W) (g : W) ↦ {z : W | ∃ y ∈ C, z = y * g}
```

<a id="def-p1c-sjv"></a>
**`P1C.sJV`** (line 38). [1]'s map `S` on simplices:

```lean
def P1C.sJV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) × Set W → Finset (B →₀ ℝ) × Set W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : Finset (B →₀ ℝ) × Set W) ↦
  (Finset.image (F49.tauC χ true) x.1, P1C.rtr x.2 (F48.levProd χ x.1 0 * χ.prod false))
```

Uses: [`F48.levProd`](VERIFY-DEFINITIONS-2.md#def-f48-levprod), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1C.rtr`](VERIFY-DEFINITIONS-3.md#def-p1c-rtr).

<a id="def-p1c-srjv"></a>
**`P1C.srJV`** (line 44). [1]'s map `S R` on simplices:

```lean
def P1C.srJV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) × Set W → Finset (B →₀ ℝ) × Set W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : Finset (B →₀ ℝ) × Set W) ↦
  (Finset.image (F49.tauC χ false) x.1,
    P1C.rtr x.2 ((List.map (F48.levProd χ x.1) (List.range (χ.order + 1))).prod * χ.prod false))
```

Uses: [`F48.levProd`](VERIFY-DEFINITIONS-2.md#def-f48-levprod), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F49.tauC`](VERIFY-DEFINITIONS-2.md#def-f49-tauc), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1C.rtr`](VERIFY-DEFINITIONS-3.md#def-p1c-rtr), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-p1c-fpt"></a>
**`P1C.Fpt`** (line 51). The map `F` of the text on the points `(b, y)`, for the pair `(J, J')` with `J` the class of colour `true` of `χ`: `F(b, y) = (b, y)` if `b = -α_j` with `j ∈ J`, and `F(b, y) = (c_{J'} b, -y)` otherwise.

```lean
def P1C.Fpt : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (z : F16.CPFVtx B) ↦
  if ∃ (j : B), χ.colour j = true ∧ z.root = -F16.simpleRoot j then z
  else { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) z.root, pt := -z.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p1c-negv"></a>
**`P1C.negV`** (line 57). The map `(b, y) ↦ (b, -y)` on points.

```lean
def P1C.negV : {B : Type} → F16.CPFVtx B → F16.CPFVtx B :=
fun {B : Type} (z : F16.CPFVtx B) ↦ { root := z.root, pt := -z.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

## File `Library/Steps/P1c53b.lean`

<a id="def-p1c53b-wf"></a>
**`P1C53B.WF`** (line 13). `W_f` (Section 4.3): the pointwise stabiliser of `λ(f)`.

```lean
def P1C53B.WF : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → Finset W :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) ↦
  {w : W | ∀ a ∈ f, ((F16.CoxeterSystem.geometricRepresentation cs) w) (P1OF.lamL χ a) = P1OF.lamL χ a}
```

Uses: [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/P1c75f.lean`

<a id="def-p1c75f-chainsk"></a>
**`P1C75F.ChainsK`** (line 18). The chain space `C~_n(Δ; K)`: coefficients in the field `K` on the `n`-faces.

```lean
@[reducible] def P1C75F.ChainsK.{u_1, u_2} : (K : Type u_1) →
  [Field K] → {V : Type u_2} → Finset (Finset V) → ℤ → Type (max u_1 u_2) :=
fun (K : Type u_1) [Field K] {V : Type u_2} (Δ : Finset (Finset V)) (n : ℤ) ↦ ↥(F1.faces Δ n) → K
```

Uses: [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-p1c75f-bdk"></a>
**`P1C75F.bdK`** (line 22). The boundary map `C~_m(Δ; K) → C~_n(Δ; K)` (used with `m = n + 1`):

```lean
def P1C75F.bdK.{u_1, u_2} : (K : Type u_1) →
  [inst : Field K] →
    {V : Type u_2} →
      [LinearOrder V] → (Δ : Finset (Finset V)) → (m n : ℤ) → P1C75F.ChainsK K Δ m →ₗ[K] P1C75F.ChainsK K Δ n :=
fun (K : Type u_1) [Field K] {V : Type u_2} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) ↦
  ((F1.bdMatrix Δ m n).map Int.cast).mulVecLin
```

Uses: [`F1.bdMatrix`](VERIFY-DEFINITIONS.md#def-f1-bdmatrix), [`P1C75F.ChainsK`](VERIFY-DEFINITIONS-3.md#def-p1c75f-chainsk), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-p1c75f-homologyk"></a>
**`P1C75F.homologyK`** (line 27). Reduced simplicial homology `H~_n(Δ; K)`:

```lean
@[reducible] def P1C75F.homologyK.{u_1, u_2} : (K : Type u_1) →
  [Field K] → {V : Type u_2} → [LinearOrder V] → Finset (Finset V) → ℤ → Type (max u_1 u_2) :=
fun (K : Type u_1) [Field K] {V : Type u_2} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) ↦
  ↥(P1C75F.bdK K Δ n (n - 1)).ker ⧸
    Submodule.comap (P1C75F.bdK K Δ n (n - 1)).ker.subtype (P1C75F.bdK K Δ (n + 1) n).range
```

Uses: [`P1C75F.bdK`](VERIFY-DEFINITIONS-3.md#def-p1c75f-bdk), [`P1C75F.ChainsK`](VERIFY-DEFINITIONS-3.md#def-p1c75f-chainsk), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-p1c75f-iscmk"></a>
**`P1C75F.IsCMK`** (line 32). Cohen--Macaulay over `K` (Reisner's condition with coefficients in `K`).

```lean
def P1C75F.IsCMK.{u_1, u_2} : (K : Type u_1) →
  [Field K] → {V : Type u_2} → [LinearOrder V] → Finset (Finset V) → Prop :=
fun (K : Type u_1) [Field K] {V : Type u_2} [LinearOrder V] (Δ : Finset (Finset V)) ↦
  F1.IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i < F1.dim (F1.link Δ s), Subsingleton (P1C75F.homologyK K (F1.link Δ s) i)
```

Uses: [`P1C75F.homologyK`](VERIFY-DEFINITIONS-3.md#def-p1c75f-homologyk), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

## File `Library/Steps/P1conn.lean`

<a id="def-p1conn-gr"></a>
**`P1CONN.gr`** (line 20). The graph of a complex with the vertices of `S` removed: the vertices are the vertices of `Δ` outside `S`, the edges the faces `{u, v}`, `u ≠ v`.

```lean
def P1CONN.gr : {V : Type} →
  [DecidableEq V] → (Δ : Finset (Finset V)) → (S : Finset V) → SimpleGraph { v : V // {v} ∈ Δ ∧ v ∉ S } :=
fun {V : Type} [DecidableEq V] (Δ : Finset (Finset V)) (S : Finset V) ↦
  { Adj := fun (u v : { v : V // {v} ∈ Δ ∧ v ∉ S }) ↦ ↑u ≠ ↑v ∧ {↑u, ↑v} ∈ Δ, symm := ⋯, loopless := ⋯ }
```

<a id="def-p1conn-rem"></a>
**`P1CONN.rem`** (line 26). `Δ - S`: the faces of `Δ` that contain no vertex of `S`.

```lean
def P1CONN.rem : {V : Type} → [DecidableEq V] → Finset (Finset V) → Finset V → Finset (Finset V) :=
fun {V : Type} [DecidableEq V] (Δ : Finset (Finset V)) (S : Finset V) ↦ {s ∈ Δ | Disjoint s S}
```

<a id="def-p1conn-iskcm"></a>
**`P1CONN.IsKCM`** (line 29). `Δ` is `k`-Cohen-Macaulay over `ℤ`: the removal of any set of fewer than `k` vertices leaves a Cohen-Macaulay complex of the same dimension.

```lean
def P1CONN.IsKCM : {V : Type} → [LinearOrder V] → ℕ → Finset (Finset V) → Prop :=
fun {V : Type} [LinearOrder V] (k : ℕ) (Δ : Finset (Finset V)) ↦
  ∀ (S : Finset V), S.card < k → F1.IsCM (P1CONN.rem Δ S) ∧ F1.dim (P1CONN.rem Δ S) = F1.dim Δ
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`P1CONN.rem`](VERIFY-DEFINITIONS-3.md#def-p1conn-rem).

## File `Library/Steps/P1hom.lean`

<a id="def-p1hom-labv"></a>
**`P1HOM.labV`** (line 14). The label of a vertex `(a, y)`.

```lean
def P1HOM.labV : {B : Type} → FUSS.FussVtx B → (B →₀ ℝ) × ℕ :=
fun {B : Type} (x : FUSS.FussVtx B) ↦ (x.root, x.colour)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-p1hom-sgnv"></a>
**`P1HOM.sgnV`** (line 18). The orientation sign of the vertex `x` in the face `S` (faces oriented by the label order `ρ`).

```lean
def P1HOM.sgnV : {B : Type} → ((B →₀ ℝ) × ℕ → ℕ) → Finset (FUSS.FussVtx B) → FUSS.FussVtx B → ℚ :=
fun {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (S : Finset (FUSS.FussVtx B)) (x : FUSS.FussVtx B) ↦
  (-1) ^ {y ∈ S | ρ (P1HOM.labV y) < ρ (P1HOM.labV x)}.card
```

Uses: [`P1HOM.labV`](VERIFY-DEFINITIONS-3.md#def-p1hom-labv), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-p1hom-bdch"></a>
**`P1HOM.bdCh`** (line 24). 

```lean
def P1HOM.bdCh : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → (Finset (FUSS.FussVtx B) → ℚ) → Finset (FUSS.FussVtx B) → ℚ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (c : Finset (FUSS.FussVtx B) → ℚ)
    (T : Finset (FUSS.FussVtx B)) ↦
  ∑ S ∈ P1OF.cpfL cs κ m, ∑ x ∈ S, if S.erase x = T then P1HOM.sgnV ρ S x * c S else 0
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1HOM.sgnV`](VERIFY-DEFINITIONS-3.md#def-p1hom-sgnv), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-p1hom-actch"></a>
**`P1HOM.actCh`** (line 34). The action of `w ∈ W` on chains: `(w c)(S) = c(w⁻¹ S)`.

```lean
def P1HOM.actCh : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → (Finset (FUSS.FussVtx B) → ℚ) → Finset (FUSS.FussVtx B) → ℚ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (c : Finset (FUSS.FussVtx B) → ℚ)
    (S : Finset (FUSS.FussVtx B)) ↦
  c
    (Finset.image
      (fun (x : FUSS.FussVtx B) ↦
        { root := x.root, colour := x.colour, pt := ((F16.CoxeterSystem.geometricRepresentation cs) w⁻¹) x.pt })
      S)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/P1l42.lean`

<a id="def-p1l42-e"></a>
**`P1L42.E`** (line 14). The form `E(a, b) = (a, c_K λ(b))` of Section 4.2.

```lean
def P1L42.E : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a b : B →₀ ℝ) ↦
  ((F16.CoxeterMatrix.geometricForm M) a)
    (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (TWU.lamV χ b))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`TWU.lamV`](VERIFY-DEFINITIONS.md#def-twu-lamv).

## File `Library/Steps/P1l61.lean`

<a id="def-p1l61-gam"></a>
**`P1L61.gam`** (line 15). `γ = c_K c_J`.

```lean
def P1L61.gam : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod false * χ.prod true
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-p1l61-uf"></a>
**`P1L61.uf`** (line 25). `u(f)`: the product of the reflections of the labels of `f`, in increasing order of `ρ`.

```lean
def P1L61.uf : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (f : Finset ((B →₀ ℝ) × ℕ)) ↦
  (List.map (fun (a : (B →₀ ℝ) × ℕ) ↦ F16.rootRefl cs a.1)
      (f.toList.mergeSort fun (a b : (B →₀ ℝ) × ℕ) ↦ decide (ρ a ≤ ρ b))).prod
```

Uses: [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl).

## File `Library/Steps/P1lift.lean`

<a id="def-p1lift-refl"></a>
**`P1LIFT.refl`** (line 20). The orthogonal reflection `t_r` in the vector `r`: the reflection of `V` in the hyperplane orthogonal to `r`.

```lean
def P1LIFT.refl.{u} : {V : Type u} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → V → V ≃ₗᵢ[ℝ] V :=
fun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r : V) ↦ (ℝ ∙ r)ᗮ.reflection
```

<a id="def-p1lift-isrootsystem"></a>
**`P1LIFT.IsRootSystem`** (line 23). A (reduced) root system in the Euclidean space `V`: a finite set of nonzero vectors that meets each line in at most a pair `r, -r` and that is stable under its own reflections.

```lean
structure P1LIFT.IsRootSystem.{u} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Φ : Finset V) : Prop
number of parameters: 4
fields:
  P1LIFT.IsRootSystem.ne_zero : ∀ r ∈ Φ, r ≠ 0
  P1LIFT.IsRootSystem.line : ∀ r ∈ Φ, ∀ (c : ℝ), c • r ∈ Φ → c = 1 ∨ c = -1
  P1LIFT.IsRootSystem.refl_mem : ∀ r ∈ Φ, ∀ s ∈ Φ, (P1LIFT.refl r) s ∈ Φ
constructor:
  P1LIFT.IsRootSystem.mk.{u} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Φ : Finset V}
    (ne_zero : ∀ r ∈ Φ, r ≠ 0) (line : ∀ r ∈ Φ, ∀ (c : ℝ), c • r ∈ Φ → c = 1 ∨ c = -1)
    (refl_mem : ∀ r ∈ Φ, ∀ s ∈ Φ, (P1LIFT.refl r) s ∈ Φ) : P1LIFT.IsRootSystem Φ
```

Uses: [`P1LIFT.refl`](VERIFY-DEFINITIONS-3.md#def-p1lift-refl).

<a id="def-p1lift-isnonnegcomb"></a>
**`P1LIFT.IsNonnegComb`** (line 30). `v` is a combination of the vectors of the finite set `Δ` with coefficients `≥ 0`.

```lean
def P1LIFT.IsNonnegComb.{u} : {V : Type u} →
  [inst : NormedAddCommGroup V] → [InnerProductSpace ℝ V] → Finset V → V → Prop :=
fun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Δ : Finset V) (v : V) ↦
  ∃ (c : V → ℝ), (∀ s ∈ Δ, 0 ≤ c s) ∧ v = ∑ s ∈ Δ, c s • s
```

<a id="def-p1lift-issimplesystem"></a>
**`P1LIFT.IsSimpleSystem`** (line 34). `Δ` is a simple system of the root system `Φ`: linearly independent roots such that each root is a combination of them with all coefficients `≥ 0` or with all coefficients `≤ 0`.

```lean
structure P1LIFT.IsSimpleSystem.{u} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Φ Δ : Finset V) : Prop
number of parameters: 5
fields:
  P1LIFT.IsSimpleSystem.subset : Δ ⊆ Φ
  P1LIFT.IsSimpleSystem.indep : LinearIndepOn ℝ id ↑Δ
  P1LIFT.IsSimpleSystem.signs : ∀ r ∈ Φ, P1LIFT.IsNonnegComb Δ r ∨ P1LIFT.IsNonnegComb Δ (-r)
constructor:
  P1LIFT.IsSimpleSystem.mk.{u} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Φ Δ : Finset V}
    (subset : Δ ⊆ Φ) (indep : LinearIndepOn ℝ id ↑Δ)
    (signs : ∀ r ∈ Φ, P1LIFT.IsNonnegComb Δ r ∨ P1LIFT.IsNonnegComb Δ (-r)) : P1LIFT.IsSimpleSystem Φ Δ
```

Uses: [`P1LIFT.IsNonnegComb`](VERIFY-DEFINITIONS-3.md#def-p1lift-isnonnegcomb).

<a id="def-p1lift-posroots"></a>
**`P1LIFT.posRoots`** (line 41). The positive roots `Φ⁺` of `Φ` for the simple system `Δ`.

```lean
def P1LIFT.posRoots.{u} : {V : Type u} →
  [inst : NormedAddCommGroup V] → [InnerProductSpace ℝ V] → Finset V → Finset V → Finset V :=
fun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Φ Δ : Finset V) ↦
  Finset.filter (P1LIFT.IsNonnegComb Δ) Φ
```

Uses: [`P1LIFT.IsNonnegComb`](VERIFY-DEFINITIONS-3.md#def-p1lift-isnonnegcomb).

<a id="def-p1lift-simpleroots"></a>
**`P1LIFT.simpleRoots`** (line 44). The simple roots of a finite set `P` of positive roots: the elements of `P` that are not combinations with coefficients `≥ 0` of the other elements of `P`.

```lean
def P1LIFT.simpleRoots.{u} : {V : Type u} →
  [inst : NormedAddCommGroup V] → [InnerProductSpace ℝ V] → Finset V → Finset V :=
fun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Finset V) ↦
  {r ∈ P | ¬P1LIFT.IsNonnegComb (P.erase r) r}
```

Uses: [`P1LIFT.IsNonnegComb`](VERIFY-DEFINITIONS-3.md#def-p1lift-isnonnegcomb).

<a id="def-p1lift-isfacet"></a>
**`P1LIFT.IsFacet`** (line 76). A facet: a face that is maximal for inclusion.

```lean
def P1LIFT.IsFacet.{v} : {E : Type v} → Finset (Finset E) → Finset E → Prop :=
fun {E : Type v} (K : Finset (Finset E)) (C : Finset E) ↦ C ∈ K ∧ ∀ s ∈ K, C ⊆ s → C = s
```

<a id="def-p1lift-facet"></a>
**`P1LIFT.Facet`** (line 79). The type of the facets of `K`.

```lean
structure P1LIFT.Facet.{v} {E : Type v} (K : Finset (Finset E)) : Type v
number of parameters: 2
fields:
  P1LIFT.Facet.val : Finset E
  P1LIFT.Facet.isFacet : P1LIFT.IsFacet K self.val
constructor:
  P1LIFT.Facet.mk.{v} {E : Type v} {K : Finset (Finset E)} (val : Finset E) (isFacet : P1LIFT.IsFacet K val) :
    P1LIFT.Facet K
```

Uses: [`P1LIFT.IsFacet`](VERIFY-DEFINITIONS-3.md#def-p1lift-isfacet).

<a id="def-p1lift-ispure"></a>
**`P1LIFT.IsPure`** (line 89). `K` is pure of dimension `n - 1`: every facet has `n` vertices.

```lean
def P1LIFT.IsPure.{v} : {E : Type v} → Finset (Finset E) → ℕ → Prop :=
fun {E : Type v} (K : Finset (Finset E)) (n : ℕ) ↦ ∀ (C : Finset E), P1LIFT.IsFacet K C → C.card = n
```

Uses: [`P1LIFT.IsFacet`](VERIFY-DEFINITIONS-3.md#def-p1lift-isfacet).

<a id="def-p1lift-posperp"></a>
**`P1LIFT.posPerp`** (line 119). `Φ⁺_y(f)`: the positive roots orthogonal to all `y(a)`, `a ∈ f`.

```lean
def P1LIFT.posPerp.{u, v} : {V : Type u} →
  [inst : NormedAddCommGroup V] →
    [InnerProductSpace ℝ V] → {L : Type v} → Finset V → Finset V → (L → V) → Finset L → Finset V :=
fun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L : Type v} (Φ Δ : Finset V) (y : L → V)
    (f : Finset L) ↦
  {r ∈ P1LIFT.posRoots Φ Δ | ∀ a ∈ f, inner ℝ r (y a) = 0}
```

Uses: [`P1LIFT.posRoots`](VERIFY-DEFINITIONS-3.md#def-p1lift-posroots).

<a id="def-p1lift-wallroot"></a>
**`P1LIFT.wallRoot`** (line 134). `g_y(C, k)`: the positive root orthogonal to `y(C \ k)`, if there is one (and the vector `0` if there is none).

```lean
def P1LIFT.wallRoot.{u, v} : {V : Type u} →
  [inst : NormedAddCommGroup V] →
    [InnerProductSpace ℝ V] → {L : Type v} → Finset V → Finset V → (L → V) → Finset L → L → V :=
fun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L : Type v} (Φ Δ : Finset V) (y : L → V) (C : Finset L)
    (k : L) ↦
  if h : (P1LIFT.posPerp Φ Δ y (C.erase k)).Nonempty then Exists.choose h else 0
```

Uses: [`P1LIFT.posPerp`](VERIFY-DEFINITIONS-3.md#def-p1lift-posperp).

## File `Library/Steps/P1o5.lean`

<a id="def-p1of-iscl"></a>
**`P1OF.IsCl`** (line 53). 

```lean
def P1OF.IsCl : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Finset ((B →₀ ℝ) × ℕ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) ↦
  C ∈ P1OF.gammaP χ m ∧ C.card = Fintype.card B
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

<a id="def-p1of-islabord"></a>
**`P1OF.IsLabOrd`** (line 77). a rank `ρ`, injective on the labels, with `pos a < pos b → ρ a < ρ b`.

```lean
def P1OF.IsLabOrd : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) ↦
  Set.InjOn ρ ↑(FUSS.labelsM cs m) ∧
    ∀ a ∈ FUSS.labelsM cs m, ∀ b ∈ FUSS.labelsM cs m, P1OF.pos χ m a < P1OF.pos χ m b → ρ a < ρ b
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm).

<a id="def-p1of-lexlt"></a>
**`P1OF.lexLt`** (line 84). LEX (Section 4.2): clusters are written as increasing lists of labels and compared lexicographically; here the increasing list of the ranks `ρ` of the labels of `C` against that of `C'`.

```lean
def P1OF.lexLt : {B : Type} → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) → Prop :=
fun {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (C C' : Finset ((B →₀ ℝ) × ℕ)) ↦
  List.Lex (fun (x1 x2 : ℕ) ↦ x1 < x2) ((Finset.image ρ C).sort fun (x1 x2 : ℕ) ↦ x1 ≤ x2)
    ((Finset.image ρ C').sort fun (x1 x2 : ℕ) ↦ x1 ≤ x2)
```

<a id="def-p1of-dset"></a>
**`P1OF.Dset`** (line 90). `D(C)` (Section 4.2): the labels `k ∈ C` such that `C \ k` lies in an earlier cluster.

```lean
def P1OF.Dset : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) ↦
  {k ∈ C | ∃ (C' : Finset ((B →₀ ℝ) × ℕ)), P1OF.IsCl χ m C' ∧ C.erase k ⊆ C' ∧ P1OF.lexLt ρ C' C}
```

Uses: [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.lexLt`](VERIFY-DEFINITIONS-3.md#def-p1of-lexlt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1of-wallr"></a>
**`P1OF.wallR`** (line 95). Lemma 4.4 `g(C, k)`: a positive root orthogonal to `y(a)` for every `a ∈ C`, `a ≠ k` (chosen; it is unique by Lemma 4.4).

```lean
def P1OF.wallR.{u_1} : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → {α : Type u_1} → CoxeterSystem M W → (α → B →₀ ℝ) → Finset α → α → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {α : Type u_1} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α)
    (k : α) ↦
  Classical.epsilon fun (r : B →₀ ℝ) ↦
    r ∈ F16.positiveRoots cs ∧ ∀ a ∈ C, a ≠ k → ((F16.CoxeterMatrix.geometricForm M) r) (y a) = 0
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1of-isnegroot"></a>
**`P1OF.IsNegRoot`** (line 106). 

```lean
def P1OF.IsNegRoot : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v : B →₀ ℝ) ↦ -v ∈ F16.positiveRoots cs
```

Uses: [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1of-tset"></a>
**`P1OF.Tset`** (line 132). `T(C, z) = D(C) ∪ {k ∈ C : z g(C, k) < 0}` (Theorem 5.2), `g(C, k)` the wall root for `λ`.

```lean
def P1OF.Tset : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → W → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) ↦
  P1OF.Dset χ m ρ C ∪
    {k ∈ C | P1OF.IsNegRoot cs (((F16.CoxeterSystem.geometricRepresentation cs) z) (P1OF.wallR cs (P1OF.lamL χ) C k))}
```

Uses: [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`P1OF.wallR`](VERIFY-DEFINITIONS-3.md#def-p1of-wallr), [`P1OF.IsNegRoot`](VERIFY-DEFINITIONS-3.md#def-p1of-isnegroot), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset).

<a id="def-p1of-phip"></a>
**`P1OF.PhiP`** (line 137). `Φ⁺(f)` (Section 4.3): the positive roots orthogonal to `λ(a)` for all `a ∈ f`.

```lean
def P1OF.PhiP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → Set (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) ↦
  {r : B →₀ ℝ | r ∈ F16.positiveRoots cs ∧ ∀ a ∈ f, ((F16.CoxeterMatrix.geometricForm M) r) (P1OF.lamL χ a) = 0}
```

Uses: [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-p1of-pif"></a>
**`P1OF.PiF`** (line 141). `Π(f)` (Section 4.3): the simple roots of `Φ⁺(f)`, the elements of `Φ⁺(f)` that are not a nonnegative combination of other elements of `Φ⁺(f)`.

```lean
def P1OF.PiF : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → Set (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) ↦
  {r : B →₀ ℝ |
    r ∈ P1OF.PhiP cs χ f ∧
      ¬∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
          ↑s ⊆ P1OF.PhiP cs χ f \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}
```

Uses: [`P1OF.PhiP`](VERIFY-DEFINITIONS-3.md#def-p1of-phip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1of-isfirst"></a>
**`P1OF.IsFirst`** (line 147). an `m`-cluster containing `f` that comes before every other `m`-cluster containing `f` in LEX.

```lean
def P1OF.IsFirst : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C f : Finset ((B →₀ ℝ) × ℕ)) ↦
  P1OF.IsCl χ m C ∧ f ⊆ C ∧ ∀ (C' : Finset ((B →₀ ℝ) × ℕ)), P1OF.IsCl χ m C' → f ⊆ C' → C' ≠ C → P1OF.lexLt ρ C C'
```

Uses: [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.lexLt`](VERIFY-DEFINITIONS-3.md#def-p1of-lexlt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/P1red14.lean`

<a id="def-p1red14-pc"></a>
**`P1RED14.pc`** (line 19). The nodes of the component `c` of the Coxeter graph.

```lean
def P1RED14.pc : {B : Type} → (M : CoxeterMatrix B) → (F16.coxeterGraph M).ConnectedComponent → B → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (c : (F16.coxeterGraph M).ConnectedComponent) (b : B) ↦ b ∈ c.supp
```

Uses: [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

## File `Library/Steps/P1sec2.lean`

<a id="def-p1sec2-xf"></a>
**`P1SEC2.XF`** (line 63). `X_f = span {λ(a) : a ∈ f}`.

```lean
def P1SEC2.XF : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) ↦
  Submodule.span ℝ (P1OF.lamL χ '' ↑f)
```

Uses: [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1sec2-innc"></a>
**`P1SEC2.InNC`** (line 96). `w ≤ γ` in the absolute order: `ℓ_T(w) + ℓ_T(w⁻¹ γ) = ℓ_T(γ)`, `γ = c_K c_J`.

```lean
def P1SEC2.InNC : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → W → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (w : W) ↦
  F9.reflLength cs w + F9.reflLength cs (w⁻¹ * P1L61.gam χ) = F9.reflLength cs (P1L61.gam χ)
```

Uses: [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1sec2-isdjvproduct"></a>
**`P1SEC2.IsDJVProduct`** (line 101). The reflection product `p` of a face in the definition of the parking complex by Douvropoulos and Josuat-Vergès (Definitions 2.14 to 2.18): noncrossing, of reflection length `|f|`, with fixed space the orthogonal complement of the roots of `f`.

```lean
def P1SEC2.IsDJVProduct : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → W → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (p : W) ↦
  P1SEC2.InNC cs χ p ∧
    F9.reflLength cs p = f.card ∧
      ∀ (x : B →₀ ℝ), x ∈ PRINTBR.fixSp cs p ↔ ∀ a ∈ f, ((F16.CoxeterMatrix.geometricForm M) a.1) x = 0
```

Uses: [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`P1SEC2.InNC`](VERIFY-DEFINITIONS-3.md#def-p1sec2-innc), [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

## File `Library/Steps/P1t51brs.lean`

<a id="def-p1t51b-swapc"></a>
**`P1T51B.swapC`** (line 17). The colouring `(K, J)`: the colours exchanged.

```lean
def P1T51B.swapC : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.Bicolouring cs :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  { colour := fun (i : B) ↦ !χ.colour i, comm := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p1t51b-h"></a>
**`P1T51B.H`** (line 25). 

```lean
def P1T51B.H : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if ∃ (i : B), χ.colour i = false ∧ a.1 = -F16.simpleRoot i then a
  else
    if ∃ (j : B), χ.colour j = true ∧ a.1 = -F16.simpleRoot j then (-a.1, m)
    else
      if ∃ (j : B), χ.colour j = true ∧ a.1 = F16.simpleRoot j then if a.2 = 1 then (-a.1, 1) else (a.1, a.2 - 1)
      else (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) a.1, a.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p1t51b-cpfpos"></a>
**`P1T51B.cpfPos`** (line 33). the faces `[f, w]` of Section 5.1 (`pf`) whose labels are positive, `f` a face of the `m`-cluster complex, `w ∈ W`.

```lean
def P1T51B.cpfPos : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Finset.image (fun (p : Finset ((B →₀ ℝ) × ℕ) × W) ↦ P1OF.pf χ p.1 p.2)
    ({f ∈ P1OF.gammaP χ m | ∀ a ∈ f, a.1 ∈ F16.positiveRoots cs} ×ˢ Finset.univ)
```

Uses: [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`P1OF.pf`](VERIFY-DEFINITIONS.md#def-p1of-pf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

## File `Library/Steps/P1t51bt.lean`

<a id="def-p1t51bt-tplus"></a>
**`P1T51BT.Tplus`** (line 14). `T^+(C, w)` of eq.

```lean
def P1T51BT.Tplus : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → W → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (w : W) ↦
  {a ∈ C | P1T51B.H χ m a ∈ P1OF.Tset cs (P1T51B.swapC χ) m ρ' (Finset.image (P1T51B.H χ m) C) (w * χ.prod false)}
```

Uses: [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1T51B.H`](VERIFY-DEFINITIONS-3.md#def-p1t51b-h), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.Tset`](VERIFY-DEFINITIONS-3.md#def-p1of-tset), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

## File `Library/Steps/P1t63.lean`

<a id="def-p1t63-pic"></a>
**`P1T63.piC`** (line 15). `π(C) = γ u(D(C))⁻¹`, `γ = c_K c_J`, `u` the product of the reflections of the labels in increasing order.

```lean
def P1T63.piC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → W :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) ↦
  P1L61.gam χ * (P1L61.uf cs ρ (P1OF.Dset χ m ρ C))⁻¹
```

Uses: [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1L61.uf`](VERIFY-DEFINITIONS-3.md#def-p1l61-uf), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset).

<a id="def-p1t63-orb"></a>
**`P1T63.orb`** (line 31). The `W`-orbit of `X`.

```lean
def P1T63.orb : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Set (Submodule ℝ (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  {Y : Submodule ℝ (B →₀ ℝ) | ∃ (u : W), Y = Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) u) X}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-p1t63-isexp"></a>
**`P1T63.IsExp`** (line 60). `b` gives the exponents of the flats: `χ(A^X, t) = ∏_i (t - b_i^X)` for every flat `X` and every integer `t`.

```lean
def P1T63.IsExp : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      CoxeterSystem M W →
        (Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) →
          ((X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ ↥X) → ℕ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ ↥X) → ℕ) ↦
  ∀ (X : Submodule ℝ (B →₀ ℝ)),
    P2T1.IsFlat cs X → ∀ (t : ℤ), P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ ↥X), (t - ↑(b X i))
```

Uses: [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`P2T1.chiX`](VERIFY-DEFINITIONS-3.md#def-p2t1-chix).

## File `Library/Steps/P1t64.lean`

<a id="def-p1t64-col"></a>
**`P1T64.col`** (line 18). `col_C(a)`: the number of the partners `l < a` of `a`, a partner being a label `l ≠ a` such that `(C ∖ a) ∪ l` is a cluster.

```lean
def P1T64.col : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → (B →₀ ℝ) × ℕ → ℕ :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (a : (B →₀ ℝ) × ℕ) ↦
  {l ∈ FUSS.labelsM cs m | l ≠ a ∧ P1OF.IsCl χ m (insert l (C.erase a)) ∧ ρ l < ρ a}.card
```

Uses: [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm).

<a id="def-p1t64-ceq"></a>
**`P1T64.Ceq`** (line 25). 

```lean
def P1T64.Ceq : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → ℕ → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) ↦
  {a ∈ C | P1T64.col χ m ρ C a = k}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.col`](VERIFY-DEFINITIONS-3.md#def-p1t64-col).

<a id="def-p1t64-cge"></a>
**`P1T64.Cge`** (line 31). 

```lean
def P1T64.Cge : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → ℕ → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) ↦
  {a ∈ C | k ≤ P1T64.col χ m ρ C a}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.col`](VERIFY-DEFINITIONS-3.md#def-p1t64-col).

<a id="def-p1t64-del"></a>
**`P1T64.del`** (line 35). `δ_k(C) = u(C_{=k})`, `u(S)` the product of the reflections of the labels of `S` in increasing order.

```lean
def P1T64.del : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ((B →₀ ℝ) × ℕ → ℕ) → Finset ((B →₀ ℝ) × ℕ) → ℕ → W :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (k : ℕ) ↦
  P1L61.uf cs ρ (P1T64.Ceq χ m ρ C k)
```

Uses: [`P1T64.Ceq`](VERIFY-DEFINITIONS-3.md#def-p1t64-ceq), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1L61.uf`](VERIFY-DEFINITIONS-3.md#def-p1l61-uf).

<a id="def-p1t64-let"></a>
**`P1T64.leT`** (line 40). `x ≤_T y`: `ℓ_T(x) + ℓ_T(x⁻¹ y) = ℓ_T(y)`.

```lean
def P1T64.leT : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → W → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x y : W) ↦
  F9.reflLength cs x + F9.reflLength cs (x⁻¹ * y) = F9.reflLength cs y
```

Uses: [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength).

<a id="def-p1t64-multichains"></a>
**`P1T64.multichains`** (line 44). The multichains `π_1 ≤_T π_2 ≤_T ⋯ ≤_T π_m ≤_T γ` in `W` (the entry of index `i : Fin m` is `π_{i+1}`).

```lean
def P1T64.multichains : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (m : ℕ) → Set (Fin m → W) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {w : Fin m → W |
    (∀ (i j : Fin m), i ≤ j → P1T64.leT cs (w i) (w j)) ∧ ∀ (i : Fin m), P1T64.leT cs (w i) (P1L61.gam χ)}
```

Uses: [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.leT`](VERIFY-DEFINITIONS-3.md#def-p1t64-let).

<a id="def-p1t64-nm"></a>
**`P1T64.Nm`** (line 49). `N_m(π)`: the number of the multichains with first term `π_1 = π`.

```lean
def P1T64.Nm : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → W → ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (π : W) ↦
  {w : Fin m → W | w ∈ P1T64.multichains cs χ m ∧ ∀ (i : Fin m), ↑i = 0 → w i = π}.ncard
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.multichains`](VERIFY-DEFINITIONS-3.md#def-p1t64-multichains).

## File `Library/Steps/P3a1.lean`

<a id="def-printed-vector"></a>
**`Printed.Vector`** (line 19). 

```lean
@[reducible] def Printed.Vector : Type → Type :=
fun (B : Type) ↦ B →₀ ℝ
```

<a id="def-printed-labelpoint"></a>
**`Printed.labelPoint`** (line 37). 

```lean
def Printed.labelPoint : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Printed.Vector B → Printed.Vector B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : Printed.Vector B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (F16.xv χ b)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`Printed.Vector`](VERIFY-DEFINITIONS-3.md#def-printed-vector), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-printed-pointsface"></a>
**`Printed.pointsFace`** (line 73). The vertex set of the printed face [f, w].

```lean
def Printed.pointsFace : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (Printed.Vector B) → W → Finset (F16.CPFVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset (Printed.Vector B)) (w : W) ↦
  Finset.image
    (fun (b : B →₀ ℝ) ↦
      { root := b, pt := ((F16.CoxeterSystem.geometricRepresentation cs) w) (Printed.labelPoint χ b) })
    f
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`Printed.labelPoint`](VERIFY-DEFINITIONS-3.md#def-printed-labelpoint), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`Printed.Vector`](VERIFY-DEFINITIONS-3.md#def-printed-vector).

## File `Library/Steps/P3ht.lean`

<a id="def-p3ht-r0"></a>
**`P3HT.R0`** (line 22). `R₀ = F' ∘ F` on the vertices, `F'` the map of the other class.

```lean
def P3HT.R0 : (Q : F18.CoxFactor) → F16.Refl → F16.CPFVtx Q.B → F16.CPFVtx Q.B :=
fun (Q : F18.CoxFactor) (x : F16.Refl) ↦
  match (motive := F16.Refl → F16.CPFVtx Q.B → F16.CPFVtx Q.B) x with
  | F16.Refl.S => fun (v : F16.CPFVtx Q.B) ↦ F16.Fx Q.chi F16.Refl.SR (F16.Fx Q.chi F16.Refl.S v)
  | F16.Refl.SR => fun (v : F16.CPFVtx Q.B) ↦ F16.Fx Q.chi F16.Refl.S (F16.Fx Q.chi F16.Refl.SR v)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`F16.Fx`](VERIFY-DEFINITIONS.md#def-f16-fx).

<a id="def-p3ht-w0"></a>
**`P3HT.w0`** (line 27). The longest element.

```lean
def P3HT.w0 : (Q : F18.CoxFactor) → Q.G :=
fun (Q : F18.CoxFactor) ↦ F16.longest Q.cs Set.univ
```

Uses: [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-p3ht-iota"></a>
**`P3HT.iota`** (line 30). `ι(b, y) = (b*, - w₀ y)` with `b* = - w₀ b`.

```lean
def P3HT.iota : (Q : F18.CoxFactor) → F16.CPFVtx Q.B → F16.CPFVtx Q.B :=
fun (Q : F18.CoxFactor) (v : F16.CPFVtx Q.B) ↦
  { root := -((F16.CoxeterSystem.geometricRepresentation Q.cs) (P3HT.w0 Q)) v.root,
    pt := -((F16.CoxeterSystem.geometricRepresentation Q.cs) (P3HT.w0 Q)) v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`P3HT.w0`](VERIFY-DEFINITIONS-3.md#def-p3ht-w0), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-p3ht-negone"></a>
**`P3HT.NegOne`** (line 34). 

```lean
def P3HT.NegOne : F18.CoxFactor → Prop :=
fun (Q : F18.CoxFactor) ↦ ∀ (x : Q.B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation Q.cs) (P3HT.w0 Q)) x = -x
```

Uses: [`P3HT.w0`](VERIFY-DEFINITIONS-3.md#def-p3ht-w0), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/Steps/P3p214n.lean`

<a id="def-p3p214n-wbar"></a>
**`P3P214N.Wbar`** (line 16). `W_f̄` for `f̄ = (∏ f)⁻¹ c`, `c = c_J c_J'`.

```lean
@[reducible] def P3P214N.Wbar : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Finset (B →₀ ℝ) → Set W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (f : Finset (B →₀ ℝ)) ↦
  PRINTBR.ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))
```

Uses: [`PRINTBR.ncPar`](VERIFY-DEFINITIONS-3.md#def-printbr-ncpar), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F48.jvProd`](VERIFY-DEFINITIONS-2.md#def-f48-jvprod).

## File `Library/Steps/P3t95h.lean`

<a id="def-p3t95h-complexof"></a>
**`P3T95H.complexOf`** (line 28). The abstract simplicial complex of the family `K`, on the vertices that occur in `K`: a nonempty finite set of vertices is a face when it lies in a member of `K`.

```lean
def P3T95H.complexOf : {V : Type} →
  [inst : DecidableEq V] → (K : Finset (Finset V)) → AbstractSimplicialComplex ↥(K.biUnion id) :=
fun {V : Type} [DecidableEq V] (K : Finset (Finset V)) ↦
  { faces := {s : Finset ↥(K.biUnion id) | s.Nonempty ∧ ∃ σ ∈ K, ∀ v ∈ s, ↑v ∈ σ}, isRelLowerSet_faces := ⋯,
    singleton_mem := ⋯ }
```

<a id="def-p3t95h-realization"></a>
**`P3T95H.Realization`** (line 39). The geometric realization of `K` (the empty space when `K` has no vertex).

```lean
@[reducible] def P3T95H.Realization : {V : Type} → [DecidableEq V] → Finset (Finset V) → Type :=
fun {V : Type} [DecidableEq V] (K : Finset (Finset V)) ↦ (P3T95H.complexOf K).Realization
```

Uses: [`AbstractSimplicialComplex.Realization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-realization), [`P3T95H.complexOf`](VERIFY-DEFINITIONS-3.md#def-p3t95h-complexof).

<a id="def-p3t95h-spherewedgetop"></a>
**`P3T95H.sphereWedgeTop`** (line 43). The wedge of `k` spheres of dimension `d`, as an object of `TopCat`; in dimension `d < 0` it is the empty space (the sphere of dimension `-1`).

```lean
def P3T95H.sphereWedgeTop : ℤ → ℕ → TopCat :=
fun (d : ℤ) (k : ℕ) ↦ if d < 0 then ↧Empty else TopCat.sphereWedge fun (x : ULift.{0, 0} (Fin k)) ↦ d.toNat
```

Uses: [`TopCat.sphereWedge`](VERIFY-DEFINITIONS.md#def-topcat-spherewedge).

<a id="def-p3t95h-spherewedge"></a>
**`P3T95H.SphereWedge`** (line 48). The wedge of `k` spheres of dimension `d` as a space.

```lean
@[reducible] def P3T95H.SphereWedge : ℤ → ℕ → Type :=
fun (d : ℤ) (k : ℕ) ↦ ↑(P3T95H.sphereWedgeTop d k)
```

Uses: [`P3T95H.sphereWedgeTop`](VERIFY-DEFINITIONS-3.md#def-p3t95h-spherewedgetop).

## File `Library/Steps/P4nfeven.lean`

<a id="def-p4tr-lp"></a>
**`P4TR.LP`** (line 15). the labelled `m`-allowable diagonals of the polygon with vertices `0, ..., L - 1`: ends `i < j`, and the set of the letters on the side `[i, j]`.

```lean
def P4TR.LP.{u_2} : (α : Type u_2) → [Fintype α] → ℕ → ℕ → Finset (P4TR.LV α) :=
fun (α : Type u_2) [Fintype α] (m L : ℕ) ↦
  {x ∈ Finset.range L ×ˢ Finset.range L ×ˢ Finset.univ |
    x.2.1 = x.1 + m * x.2.2.card + 1 ∧ x.2.2 ≠ ∅ ∧ x.2.2 ≠ Finset.univ}
```

Uses: [`P4TR.LV`](VERIFY-DEFINITIONS-3.md#def-p4tr-lv).

<a id="def-p4tr-yp"></a>
**`P4TR.YP`** (line 28). the complex of the labelled dissections of the `L`-gon.

```lean
def P4TR.YP.{u_2} : (α : Type u_2) → [Fintype α] → ℕ → ℕ → Finset (Finset (P4TR.LV α)) :=
fun (α : Type u_2) [Fintype α] (m L : ℕ) ↦ Finset.filter (P4TR.Clq P4TR.CL) (P4TR.LP α m L).powerset
```

Uses: [`P4TR.Clq`](VERIFY-DEFINITIONS-3.md#def-p4tr-clq), [`P4TR.LP`](VERIFY-DEFINITIONS-3.md#def-p4tr-lp), [`P4TR.LV`](VERIFY-DEFINITIONS-3.md#def-p4tr-lv), [`P4TR.CL`](VERIFY-DEFINITIONS-3.md#def-p4tr-cl).

<a id="def-p4tr-gm"></a>
**`P4TR.gM`** (line 1495). relabel by `σ` and reflect the polygon with vertices `0, ..., 2h + 1` by `v ↦ 2h + 1 - v`.

```lean
def P4TR.gM.{u_1} : {α : Type u_1} → Equiv.Perm α → ℕ → P4TR.LV α → P4TR.LV α :=
fun {α : Type u_1} (σ : Equiv.Perm α) (h : ℕ) (x : P4TR.LV α) ↦
  (2 * h + 1 - x.2.1, 2 * h + 1 - x.1, Finset.image (⇑σ) x.2.2)
```

Uses: [`P4TR.LV`](VERIFY-DEFINITIONS-3.md#def-p4tr-lv).

## File `Library/Steps/P4nfodd.lean`

<a id="def-p4tr-clq"></a>
**`P4TR.Clq`** (line 232). pairwise compatible.

```lean
def P4TR.Clq.{u_1} : {α : Type u_1} → (α → α → Prop) → Finset α → Prop :=
fun {α : Type u_1} (C : α → α → Prop) (f : Finset α) ↦ ∀ x ∈ f, ∀ y ∈ f, x ≠ y → C x y
```

<a id="def-p4tr-zz"></a>
**`P4TR.zz`** (line 1184). the Euler zigzag numbers: `sec x + tan x = sum E_n x^n / n!`.

```lean
def P4TR.zz : ℕ → ℚ :=
fun (n : ℕ) ↦ ↑n.factorial * (PowerSeries.coeff n) ((1 + PowerSeries.sin ℚ) * (PowerSeries.cos ℚ)⁻¹)
```

<a id="def-p4tr-sz"></a>
**`P4TR.sz`** (line 1188). the signed number `(-1)^(n/2) E_n`.

```lean
def P4TR.sz : ℕ → ℚ :=
fun (n : ℕ) ↦ (-1) ^ (n / 2) * P4TR.zz n
```

Uses: [`P4TR.zz`](VERIFY-DEFINITIONS-3.md#def-p4tr-zz).

<a id="def-p4tr"></a>
**`P4TR.Φ`** (line 1558). the two linear factors: `(-1)^r (m b + 1) (m N + 1)^(r-1)`, and `1` at `r = 0`.

```lean
def P4TR.Φ : ℕ → ℕ → ℕ → ℕ → ℚ :=
fun (m N b r : ℕ) ↦ if r = 0 then 1 else (-1) ^ r * (↑m * ↑b + 1) * (↑m * ↑N + 1) ^ (r - 1)
```

<a id="def-p4tr-cyo"></a>
**`P4TR.cyO`** (line 1868). the cycle of `σ` through `x` (fixed points are cycles of length 1).

```lean
def P4TR.cyO.{u_1} : {α : Type u_1} → [Fintype α] → Equiv.Perm α → α → Finset α :=
fun {α : Type u_1} [Fintype α] (σ : Equiv.Perm α) (x : α) ↦ {y : α | σ.SameCycle x y}
```

<a id="def-p4tr-cycs"></a>
**`P4TR.cycs`** (line 1871). the set of the cycles of `σ`, fixed points included.

```lean
def P4TR.cycs.{u_1} : {α : Type u_1} → [Fintype α] → Equiv.Perm α → Finset (Finset α) :=
fun {α : Type u_1} [Fintype α] (σ : Equiv.Perm α) ↦ Finset.image (P4TR.cyO σ) Finset.univ
```

Uses: [`P4TR.cyO`](VERIFY-DEFINITIONS-3.md#def-p4tr-cyo).

<a id="def-p4tr-atomsg"></a>
**`P4TR.atomsG`** (line 2001). minimal nonempty invariant faces.

```lean
def P4TR.atomsG.{u_1} : {V : Type u_1} → [DecidableEq V] → Finset (Finset V) → (V → V) → Finset (Finset V) :=
fun {V : Type u_1} [DecidableEq V] (Y : Finset (Finset V)) (T : V → V) ↦
  {s ∈ Y | s.Nonempty ∧ Finset.image T s = s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → Finset.image T t = t → t = s}
```

<a id="def-p4tr-orbsum"></a>
**`P4TR.orbSum`** (line 2009). `∑ (-1)^|A|` over the faces `A` of the orbit complex (sets of atoms whose union is a face).

```lean
def P4TR.orbSum.{u_1} : {V : Type u_1} → [DecidableEq V] → Finset (Finset V) → (V → V) → ℚ :=
fun {V : Type u_1} [DecidableEq V] (Y : Finset (Finset V)) (T : V → V) ↦
  ∑ A ∈ (P4TR.atomsG Y T).powerset, if A.biUnion id ∈ Y then (-1) ^ A.card else 0
```

Uses: [`P4TR.atomsG`](VERIFY-DEFINITIONS-3.md#def-p4tr-atomsg).

<a id="def-p4tr-lv"></a>
**`P4TR.LV`** (line 2047). a labelled diagonal: ends `i < j`, and the labels on its side `[i, j]`.

```lean
@[reducible] def P4TR.LV.{u_2} : Type u_2 → Type (max 0 u_2) :=
fun (α : Type u_2) ↦ ℕ × ℕ × Finset α
```

<a id="def-p4tr-cl"></a>
**`P4TR.CL`** (line 2062). two labelled diagonals are compatible: they do not cross, and the labels are disjoint or strictly nested as the sides are.

```lean
def P4TR.CL.{u_1} : {α : Type u_1} → P4TR.LV α → P4TR.LV α → Prop :=
fun {α : Type u_1} (x y : P4TR.LV α) ↦
  x.2.1 ≤ y.1 ∧ Disjoint x.2.2 y.2.2 ∨
    y.2.1 ≤ x.1 ∧ Disjoint x.2.2 y.2.2 ∨
      x.1 ≤ y.1 ∧ y.2.1 ≤ x.2.1 ∧ y.2.2 ⊂ x.2.2 ∨ y.1 ≤ x.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ⊂ y.2.2
```

Uses: [`P4TR.LV`](VERIFY-DEFINITIONS-3.md#def-p4tr-lv).

## File `Library/Steps/P4r61.lean`

<a id="def-p4r61-rjv"></a>
**`P4R61.rJV`** (line 18). The map `R` of Josuat-Vergès on the pairs `(f, x W_f)`: `R(f, x W_f) = (R(f), x W_f κ_f)`, `κ_f = f_(0) ⋯ f_(h-1)`.

```lean
def P4R61.rJV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset (B →₀ ℝ) × Set W → Finset (B →₀ ℝ) × Set W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : Finset (B →₀ ℝ) × Set W) ↦
  (Finset.image (F16.Rphi χ) x.1, P1C.rtr x.2 (List.map (F48.levProd χ x.1) (List.range χ.order)).prod)
```

Uses: [`F48.levProd`](VERIFY-DEFINITIONS-2.md#def-f48-levprod), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1C.rtr`](VERIFY-DEFINITIONS-3.md#def-p1c-rtr), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-p4r61-sv"></a>
**`P4R61.SV`** (line 24). The printed formula for `S` on the vertices `(b, y)`: `(b, y)` if `b = -α_j`, `j` white; `(c_● b, -y)` otherwise.

```lean
def P4R61.SV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (z : F16.CPFVtx B) ↦
  if ∃ (j : B), χ.colour j = false ∧ z.root = -F16.simpleRoot j then z
  else { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) z.root, pt := -z.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p4r61-srv"></a>
**`P4R61.SRV`** (line 30). The printed formula for `S R` on the vertices `(b, y)`: `(b, y)` if `b = -α_j`, `j` black; `(c_○ b, -y)` otherwise.

```lean
def P4R61.SRV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (z : F16.CPFVtx B) ↦
  if ∃ (j : B), χ.colour j = true ∧ z.root = -F16.simpleRoot j then z
  else { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) z.root, pt := -z.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p4r61-rv"></a>
**`P4R61.RV`** (line 35). `R = S ∘ S R` on the vertices.

```lean
def P4R61.RV : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → F16.CPFVtx B → F16.CPFVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (z : F16.CPFVtx B) ↦
  P4R61.SV χ (P4R61.SRV χ z)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`P4R61.SV`](VERIFY-DEFINITIONS-3.md#def-p4r61-sv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P4R61.SRV`](VERIFY-DEFINITIONS-3.md#def-p4r61-srv).

<a id="def-p4r61-coff"></a>
**`P4R61.cOff`** (line 39). `c_(X ∖ T)`: the product of the `s_j` with `j` in the class `X` of colour `e` and `-α_j ∉ T`; these `s_j` commute.

```lean
def P4R61.cOff : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Bool → Finset (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (e : Bool) (T : Finset (B →₀ ℝ)) ↦
  {j : B | χ.colour j = e ∧ -F16.simpleRoot j ∉ T}.noncommProd cs.simple ⋯
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/P4thiv.lean`

<a id="def-p4thiv-isgn"></a>
**`P4THIV.isgn`** (line 24). The sign of a vertex map `φ` on a face `s`: `(-1)` to the number of pairs `a < b` of `s` with `φ b < φ a`.

```lean
def P4THIV.isgn : {V : Type} → [LinearOrder V] → (V → V) → Finset V → ℤ :=
fun {V : Type} [LinearOrder V] (φ : V → V) (s : Finset V) ↦ (-1) ^ {p ∈ s ×ˢ s | p.1 < p.2 ∧ φ p.2 < φ p.1}.card
```

<a id="def-p4thiv-pushmatrix"></a>
**`P4THIV.pushMatrix`** (line 28). The matrix of the chain map of `φ` in dimension `k`: the entry at `(t, s)` is `isgn φ s` if `φ s = t`, else `0`.

```lean
def P4THIV.pushMatrix : {V : Type} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (k : ℤ) → (V → V) → Matrix ↥(F1.faces Δ k) ↥(F1.faces Δ k) ℤ :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) (t s : ↥(F1.faces Δ k)) ↦
  if Finset.image φ ↑s = ↑t then P4THIV.isgn φ ↑s else 0
```

Uses: [`P4THIV.isgn`](VERIFY-DEFINITIONS-3.md#def-p4thiv-isgn), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-p4thiv-pushc"></a>
**`P4THIV.pushC`** (line 32). The chain map `C~_k(Δ; ℤ) → C~_k(Δ; ℤ)` of the vertex map `φ`.

```lean
def P4THIV.pushC : {V : Type} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (k : ℤ) → (V → V) → F1.Chains Δ k →ₗ[ℤ] F1.Chains Δ k :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) ↦ (P4THIV.pushMatrix Δ k φ).mulVecLin
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`P4THIV.pushMatrix`](VERIFY-DEFINITIONS-3.md#def-p4thiv-pushmatrix), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

## File `Library/Steps/P6ju.lean`

<a id="def-p6v-iscryst"></a>
**`P6V.IsCryst`** (line 28). `W` crystallographic: every off-diagonal Coxeter exponent is 2, 3, 4 or 6.

```lean
def P6V.IsCryst : {B' : Type} → CoxeterMatrix B' → Prop :=
fun {B' : Type} (Mx : CoxeterMatrix B') ↦
  ∀ (i j : B'), i ≠ j → Mx.M i j = 2 ∨ Mx.M i j = 3 ∨ Mx.M i j = 4 ∨ Mx.M i j = 6
```

## File `Library/Steps/P6kconj.lean`

<a id="def-p6kconj-atomact"></a>
**`P6KCONJ.atomAct`** (line 15). `g` on an atom of `K(F, w)`: the image of its vertex set under `v ↦ g.v`.

```lean
def P6KCONJ.atomAct : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → F16.AtomOf (F16.CPFVtx B) → F16.AtomOf (F16.CPFVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (g : W) (A : F16.AtomOf (F16.CPFVtx B)) ↦
  { val := Finset.image (F16.act cs g) A.val }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act).

## File `Library/Steps/P6l25.lean`

<a id="def-p6l25-parkingtrace"></a>
**`P6L25.ParkingTrace`** (line 41). Second sentence.

```lean
def P6L25.ParkingTrace : Prop :=
∀ (Q : F18.CoxFactor) (F : F16.Refl) (u : Q.G),
  2 ≤ Fintype.card Q.B →
    (∃ (g : Equiv.Perm (LTJ.Vt Q)), ∀ (v : LTJ.Vt Q), ↑(g v) = F16.Tmap Q.chi F u ↑v) ∧
      ∀ (g : Equiv.Perm (LTJ.Vt Q)),
        (∀ (v : LTJ.Vt Q), ↑(g v) = F16.Tmap Q.chi F u ↑v) →
          (∃ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k), LTJ.Induced Q g φ) ∧
            ∀ (φ : (k : ℕ) → LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) k),
              LTJ.Induced Q g φ →
                ↑(LCTRE.rchi (F16.Kfw Q.cs Q.chi F u)) =
                  LTJ.sg (↑(Fintype.card Q.B) - 1) *
                    (LinearMap.trace ℚ (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) (Fintype.card Q.B))) (φ (Fintype.card Q.B))
```

Uses: [`LTJ.Xc`](VERIFY-DEFINITIONS-3.md#def-ltj-xc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`LTJ.sg`](VERIFY-DEFINITIONS-3.md#def-ltj-sg), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`LTJ.Vt`](VERIFY-DEFINITIONS-3.md#def-ltj-vt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`LCTRO.instAddCommGroupH`](VERIFY-DEFINITIONS.md#def-lctro-instaddcommgrouph), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`LCTRO.H`](VERIFY-DEFINITIONS.md#def-lctro-h), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`LTJ.Induced`](VERIFY-DEFINITIONS-3.md#def-ltj-induced), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`LCTRO.instModuleRatH`](VERIFY-DEFINITIONS.md#def-lctro-instmodulerath), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

## File `Library/Steps/P7c56mod2.lean`

<a id="def-papervii-fixedsquare"></a>
**`PaperVII.fixedSquare`** (line 24). The fixed space of the square in the geometric representation.

```lean
def PaperVII.fixedSquare : (Q : F18.CoxFactor) → Q.G → Submodule ℝ (Q.B →₀ ℝ) :=
fun (Q : F18.CoxFactor) (w : Q.G) ↦ ((F16.CoxeterSystem.geometricRepresentation Q.cs) (w ^ 2) - LinearMap.id).ker
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-papervii-parkingon"></a>
**`PaperVII.parkingOn`** (line 28). The faces of the parking complex whose vertex vectors span a subspace of `Y`.

```lean
def PaperVII.parkingOn : (Q : F18.CoxFactor) → Submodule ℝ (Q.B →₀ ℝ) → Finset (Finset (F16.CPFVtx Q.B)) :=
fun (Q : F18.CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) ↦ {s ∈ F16.cpf Q.cs Q.chi | ∀ v ∈ s, v.pt ∈ Y}
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-papervii-reducedeuler"></a>
**`PaperVII.reducedEuler`** (line 33). The contribution of the empty face to reduced Euler characteristic is `-1`.

```lean
def PaperVII.reducedEuler : {V : Type} → Finset (Finset V) → ℤ :=
fun {V : Type} (X : Finset (Finset V)) ↦ -∑ s ∈ X, (-1) ^ s.card
```

<a id="def-papervii-spherenumber"></a>
**`PaperVII.sphereNumber`** (line 37). The sphere number is the absolute reduced Euler characteristic of the atom complex.

```lean
def PaperVII.sphereNumber : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℕ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) ↦ (PaperVII.reducedEuler (F16.Kfw Q.cs Q.chi F w)).natAbs
```

Uses: [`PaperVII.reducedEuler`](VERIFY-DEFINITIONS-3.md#def-papervii-reducedeuler), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

## File `Library/Steps/P7dict.lean`

<a id="def-p7dict-gamc"></a>
**`P7DICT.gamC`** (line 24). `gamma = c_{J'} c_J`, `J` the black class (colour `true`), `J'` the white class (colour `false`).

```lean
def P7DICT.gamC : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod false * χ.prod true
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-p7dict-isadjb"></a>
**`P7DICT.IsAdjB`** (line 27). `E(x, y) = (B x, y) = (x, T y)`.

```lean
def P7DICT.IsAdjB : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Module.End ℝ (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (T : Module.End ℝ (B →₀ ℝ)) ↦
  ∀ (x y : B →₀ ℝ), CAP11CX.Eform cs γ x y = ((F16.CoxeterMatrix.geometricForm M) x) (T y)
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`CAP11CX.Eform`](VERIFY-DEFINITIONS-2.md#def-cap11cx-eform).

<a id="def-p7dict-bstar"></a>
**`P7DICT.Bstar`** (line 33). 

```lean
def P7DICT.Bstar : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Module.End ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) ↦
  Classical.epsilon (P7DICT.IsAdjB cs γ)
```

Uses: [`P7DICT.IsAdjB`](VERIFY-DEFINITIONS-3.md#def-p7dict-isadjb).

<a id="def-p7dict-ptstab"></a>
**`P7DICT.ptStab`** (line 36). The pointwise stabiliser in `W` of a subspace `X`.

```lean
def P7DICT.ptStab : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Set W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  {g : W | ∀ x ∈ X, ((F16.CoxeterSystem.geometricRepresentation cs) g) x = x}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-p7dict-xspan"></a>
**`P7DICT.xSpan`** (line 40). `X_f = span {x(a) : a ∈ f}`, `x(a) = B* a`, the roots being the first components of the labels.

```lean
def P7DICT.xSpan : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) ↦
  Submodule.span ℝ ↑(Finset.image (fun (a : (B →₀ ℝ) × ℕ) ↦ (P7DICT.Bstar cs (P7DICT.gamC χ)) a.1) f)
```

Uses: [`P7DICT.Bstar`](VERIFY-DEFINITIONS-3.md#def-p7dict-bstar), [`P7DICT.gamC`](VERIFY-DEFINITIONS-3.md#def-p7dict-gamc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p7dict-capface"></a>
**`P7DICT.capFace`** (line 46). The face `[f, z] = {(a, z x(a)) : a ∈ f}` of this paper (a vertex being (root, colour, point)).

```lean
def P7DICT.capFace : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) ↦
  Finset.image
    (fun (a : (B →₀ ℝ) × ℕ) ↦
      { root := a.1, colour := a.2,
        pt := ((F16.CoxeterSystem.geometricRepresentation cs) z) ((P7DICT.Bstar cs (P7DICT.gamC χ)) a.1) })
    f
```

Uses: [`P7DICT.Bstar`](VERIFY-DEFINITIONS-3.md#def-p7dict-bstar), [`P7DICT.gamC`](VERIFY-DEFINITIONS-3.md#def-p7dict-gamc), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

## File `Library/Steps/P7ratt.lean`

<a id="def-papervii-relativeattachment-label"></a>
**`PaperVII.RelativeAttachment.Label`** (line 31). 

```lean
@[reducible] def PaperVII.RelativeAttachment.Label : Type → Type :=
fun (B : Type) ↦ (B →₀ ℝ) × ℕ
```

<a id="def-papervii-relativeattachment-face"></a>
**`PaperVII.RelativeAttachment.Face`** (line 32). 

```lean
@[reducible] def PaperVII.RelativeAttachment.Face : Type → Type :=
fun (B : Type) ↦ Finset (FUSS.FussVtx B)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-papervii-relativeattachment-wallblock"></a>
**`PaperVII.RelativeAttachment.WallBlock`** (line 145). The block in the printed coordinates, with its pointwise stabiliser.

```lean
def PaperVII.RelativeAttachment.WallBlock : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs →
            Finset (PaperVII.RelativeAttachment.Label B) →
              Finset (PaperVII.RelativeAttachment.Label B) → W → Set (PaperVII.RelativeAttachment.Face B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (D C : Finset (PaperVII.RelativeAttachment.Label B)) (z : W) ↦
  {S : PaperVII.RelativeAttachment.Face B |
    ∃ f ⊆ C, D ⊆ f ∧ ∃ v ∈ P7DICT.ptStab cs (P7DICT.xSpan χ D), S = P7DICT.capFace χ f (z * v)}
```

Uses: [`P7DICT.ptStab`](VERIFY-DEFINITIONS-3.md#def-p7dict-ptstab), [`PaperVII.RelativeAttachment.Label`](VERIFY-DEFINITIONS-3.md#def-papervii-relativeattachment-label), [`P7DICT.capFace`](VERIFY-DEFINITIONS-3.md#def-p7dict-capface), [`PaperVII.RelativeAttachment.Face`](VERIFY-DEFINITIONS-3.md#def-papervii-relativeattachment-face), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P7DICT.xSpan`](VERIFY-DEFINITIONS-3.md#def-p7dict-xspan).

## File `Library/Steps/P7refl.lean`

<a id="def-p7refl-fixcls"></a>
**`P7REFL.fixCls`** (line 19). The colour of the class of the simple roots whose negatives `F` fixes: `F_J = SR` has the class `J` (colour `true`), `F_{J'} = S` the class `J'` (colour `false`).

```lean
def P7REFL.fixCls : F16.Refl → Bool :=
fun (x : F16.Refl) ↦
  match x with
  | F16.Refl.S => false
  | F16.Refl.SR => true
```

Uses: [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-p7refl-lamv"></a>
**`P7REFL.lamv`** (line 24). The vector `λ(a) = c_{J'} x(a)`, `x(a) = xv a`.

```lean
def P7REFL.lamv : (Q : F18.CoxFactor) → (Q.B →₀ ℝ) → Q.B →₀ ℝ :=
fun (Q : F18.CoxFactor) (a : Q.B →₀ ℝ) ↦
  ((F16.CoxeterSystem.geometricRepresentation Q.cs) (Q.chi.prod false)) (F16.xv Q.chi a)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-p7refl-lamface"></a>
**`P7REFL.lamFace`** (line 28). The face `[T, g] = {(b, g λ(b)) : b ∈ T}` in the frame `λ`.

```lean
def P7REFL.lamFace : (Q : F18.CoxFactor) → Finset (Q.B →₀ ℝ) → Q.G → Finset (F16.CPFVtx Q.B) :=
fun (Q : F18.CoxFactor) (T : Finset (Q.B →₀ ℝ)) (g : Q.G) ↦
  Finset.image
    (fun (b : Q.B →₀ ℝ) ↦ { root := b, pt := ((F16.CoxeterSystem.geometricRepresentation Q.cs) g) (P7REFL.lamv Q b) }) T
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`P7REFL.lamv`](VERIFY-DEFINITIONS-3.md#def-p7refl-lamv), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-p7refl-uj"></a>
**`P7REFL.uJ`** (line 32). `u_T = c_{J \ J_T}`: the product of the commuting simple reflections `s_j`, `j ∈ J`, with `-α_j ∉ T`.

```lean
def P7REFL.uJ : (Q : F18.CoxFactor) → Finset (Q.B →₀ ℝ) → Q.G :=
fun (Q : F18.CoxFactor) (T : Finset (Q.B →₀ ℝ)) ↦
  (List.map Q.cs.simple {j : Q.B | Q.chi.colour j = true ∧ -F16.simpleRoot j ∉ T}.toList).prod
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-p7refl-labj"></a>
**`P7REFL.labJ`** (line 38). The label map of `F_J`: `-α_j` is fixed for `j ∈ J`, every other label goes to `c_{J'} a`.

```lean
def P7REFL.labJ : (Q : F18.CoxFactor) → (Q.B →₀ ℝ) → Q.B →₀ ℝ :=
fun (Q : F18.CoxFactor) (a : Q.B →₀ ℝ) ↦
  if ∃ (j : Q.B), Q.chi.colour j = true ∧ a = -F16.simpleRoot j then a
  else ((F16.CoxeterSystem.geometricRepresentation Q.cs) (Q.chi.prod false)) a
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/P7smod.lean`

<a id="def-p7smod-bdq"></a>
**`P7SMOD.bdQ`** (line 18). The boundary map over `ℚ`:

```lean
def P7SMOD.bdQ : {V : Type} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (m n : ℤ) → (↥(F1.faces Δ m) → ℚ) →ₗ[ℚ] ↥(F1.faces Δ n) → ℚ :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) ↦ ((F1.bdMatrix Δ m n).map Int.cast).mulVecLin
```

Uses: [`F1.bdMatrix`](VERIFY-DEFINITIONS.md#def-f1-bdmatrix), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

<a id="def-p7smod-pushq"></a>
**`P7SMOD.pushQ`** (line 23). The chain map over `ℚ` of a vertex map `φ`:

```lean
def P7SMOD.pushQ : {V : Type} →
  [LinearOrder V] → (Δ : Finset (Finset V)) → (k : ℤ) → (V → V) → (↥(F1.faces Δ k) → ℚ) →ₗ[ℚ] ↥(F1.faces Δ k) → ℚ :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) ↦
  ((P4THIV.pushMatrix Δ k φ).map Int.cast).mulVecLin
```

Uses: [`P4THIV.pushMatrix`](VERIFY-DEFINITIONS-3.md#def-p4thiv-pushmatrix), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces).

## File `Library/Steps/Phaselaw.lean`

<a id="def-phaselaw-phm"></a>
**`PHASELAW.phM`** (line 14). The matrix `(sin(x E_ab + φ) G_ab)`: the weight of the pair `(a i, a' j)` is the sine at the elapsed time `E_ab` with the frequency `x` and the phase `φ`.

```lean
def PHASELAW.phM : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℝ → ℝ → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (x φ : ℝ) ↦
  Matrix.of fun (i j : B) ↦ Real.sin (x * ↑(FANCHAR.Eab χ a a' i j) + φ) * G i j
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.Eab`](VERIFY-DEFINITIONS-2.md#def-fanchar-eab).

<a id="def-phaselaw-kcm"></a>
**`PHASELAW.kcM`** (line 19). The matrix `((p(t_a, t_b + 1) + k p(t_a + 1, t_b + 1)) G_ab)` of a clock `m` and a real number `k`.

```lean
def PHASELAW.kcM : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → Matrix B B ℝ → ℝ → (ℤ → ℝ) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (k : ℝ) (m : ℤ → ℝ) ↦
  Matrix.of fun (i j : B) ↦
    (SIGNCLK.p m (FANCHAR.time χ (a i) (FANCHAR.num χ (a i) (a' j))) (↑(HXT41.levIdx χ (a' j)) + 1) +
        k * SIGNCLK.p m (FANCHAR.time χ (a i) (FANCHAR.num χ (a i) (a' j)) + 1) (↑(HXT41.levIdx χ (a' j)) + 1)) *
      G i j
```

Uses: [`FANCHAR.num`](VERIFY-DEFINITIONS-2.md#def-fanchar-num), [`SIGNCLK.p`](VERIFY-DEFINITIONS-3.md#def-signclk-p), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`HXT41.levIdx`](VERIFY-DEFINITIONS.md#def-hxt41-levidx).

<a id="def-phaselaw-ismu"></a>
**`PHASELAW.IsMu`** (line 25). `μ = μ(k)` is the largest real zero of `[h+1]_x + k [h]_x`, where `[j]_x = S_{j-1}(x)` with the rescaled Chebyshev polynomials of the second kind (`[j]_{2 cos θ} = sin(jθ)/sin θ`).

```lean
def PHASELAW.IsMu : ℕ → ℝ → ℝ → Prop :=
fun (h : ℕ) (k μ : ℝ) ↦
  IsGreatest
    {x : ℝ |
      Polynomial.eval x (Polynomial.Chebyshev.S ℝ ↑h) + k * Polynomial.eval x (Polynomial.Chebyshev.S ℝ (↑h - 1)) = 0}
    μ
```

## File `Library/Steps/Plsph.lean`

<a id="def-plsph-closedsimplex"></a>
**`PLSPH.closedSimplex`** (line 12). The closed simplex of the face `s` in the geometric realization: barycentric coordinates on `s`.

```lean
def PLSPH.closedSimplex : {ι : Type} → Finset ι → Set (ι → ℝ) :=
fun {ι : Type} (s : Finset ι) ↦ {t : ι → ℝ | (∀ (i : ι), 0 ≤ t i) ∧ (∀ i ∉ s, t i = 0) ∧ ∑ i ∈ s, t i = 1}
```

<a id="def-plsph-openhull"></a>
**`PLSPH.openHull`** (line 15). The relative interior of the convex hull of the points `a q`, `q ∈ c` (used for affinely independent points): all convex combinations with positive coefficients.

```lean
def PLSPH.openHull : {κ ι : Type} → (κ → ι → ℝ) → Finset κ → Set (ι → ℝ) :=
fun {κ ι : Type} (a : κ → ι → ℝ) (c : Finset κ) ↦
  {t : ι → ℝ | ∃ (l : κ → ℝ), (∀ q ∈ c, 0 < l q) ∧ ∑ q ∈ c, l q = 1 ∧ t = ∑ q ∈ c, l q • a q}
```

<a id="def-plsph-issubdivision"></a>
**`PLSPH.IsSubdivision`** (line 19). `Δ'` is a complex and `a` places its vertices in `|Δ|` such that (i) the points of each face are affinely independent and lie in one closed simplex of `|Δ|`; (ii) each point of `|Δ|` is in the relative interior of the simplex of exactly one face of `Δ'`.

```lean
def PLSPH.IsSubdivision : {κ ι : Type} → [LinearOrder κ] → Finset (Finset κ) → (κ → ι → ℝ) → Finset (Finset ι) → Prop :=
fun {κ ι : Type} [LinearOrder κ] (Δ' : Finset (Finset κ)) (a : κ → ι → ℝ) (Δ : Finset (Finset ι)) ↦
  F1.IsComplex Δ' ∧
    (∀ c ∈ Δ',
        (AffineIndependent ℝ fun (q : ↥c) ↦ a ↑q) ∧ (c.Nonempty → ∃ s ∈ Δ, ∀ q ∈ c, a q ∈ PLSPH.closedSimplex s)) ∧
      ∀ t ∈ P5C511S.Realization Δ, ∃! c : Finset κ, c ∈ Δ' ∧ t ∈ PLSPH.openHull a c
```

Uses: [`PLSPH.closedSimplex`](VERIFY-DEFINITIONS-3.md#def-plsph-closedsimplex), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`PLSPH.openHull`](VERIFY-DEFINITIONS-3.md#def-plsph-openhull).

<a id="def-plsph-plhomeo"></a>
**`PLSPH.PLHomeo`** (line 25). the two complexes have a common subdivision (one complex `Δ'`, placed in `|Δ|` by `a` and in `|Γ|` by `b`).

```lean
def PLSPH.PLHomeo : {ι ι' : Type} → Finset (Finset ι) → Finset (Finset ι') → Prop :=
fun {ι ι' : Type} (Δ : Finset (Finset ι)) (Γ : Finset (Finset ι')) ↦
  ∃ (κ : Type) (x : LinearOrder κ) (Δ' : Finset (Finset κ)) (a : κ → ι → ℝ) (b : κ → ι' → ℝ),
    PLSPH.IsSubdivision Δ' a Δ ∧ PLSPH.IsSubdivision Δ' b Γ
```

Uses: [`PLSPH.IsSubdivision`](VERIFY-DEFINITIONS-3.md#def-plsph-issubdivision).

<a id="def-plsph-bdry"></a>
**`PLSPH.bdry`** (line 35). The boundary of the `d`-simplex: all proper subsets of a set with `d + 1` elements.

```lean
def PLSPH.bdry : (d : ℕ) → Finset (Finset (Fin (d + 1))) :=
fun (d : ℕ) ↦ Finset.univ.ssubsets
```

<a id="def-plsph-iscombsphere"></a>
**`PLSPH.IsCombSphere`** (line 38). it is PL homeomorphic to the boundary of the `d`-simplex, and the link of each face with `m` vertices is PL homeomorphic to the boundary of the `(d - m)`-simplex (so `m ≤ d`).

```lean
def PLSPH.IsCombSphere : {ι : Type} → [LinearOrder ι] → Finset (Finset ι) → ℕ → Prop :=
fun {ι : Type} [LinearOrder ι] (Δ : Finset (Finset ι)) (d : ℕ) ↦
  F1.IsComplex Δ ∧
    PLSPH.PLHomeo Δ (PLSPH.bdry d) ∧ ∀ s ∈ Δ, ∃ (k : ℕ), k + s.card = d ∧ PLSPH.PLHomeo (F1.link Δ s) (PLSPH.bdry k)
```

Uses: [`PLSPH.bdry`](VERIFY-DEFINITIONS-3.md#def-plsph-bdry), [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`PLSPH.PLHomeo`](VERIFY-DEFINITIONS-3.md#def-plsph-plhomeo).

## File `Library/Steps/Plsphw.lean`

<a id="def-plsph-joinc"></a>
**`PLSPH.joinC`** (line 14). the disjoint unions of one face of each.

```lean
def PLSPH.joinC : {K : Type} →
  [Fintype K] → {ι : K → Type} → ((k : K) → Finset (Finset (ι k))) → Finset (Finset ((k : K) × ι k)) :=
fun {K : Type} [Fintype K] {ι : K → Type} (Φ : (k : K) → Finset (Finset (ι k))) ↦
  Finset.image (fun (f : (i : K) → Finset (ι i)) ↦ Finset.univ.sigma f) (Fintype.piFinset Φ)
```

<a id="def-plsph-joinray"></a>
**`PLSPH.joinRay`** (line 19). The vectors of the product fan: the vector of a vertex of the factor `k`, put in the component `k`.

```lean
def PLSPH.joinRay : {K : Type} →
  {U ι : K → Type} → [(k : K) → AddCommGroup (U k)] → ((k : K) → ι k → U k) → (k : K) × ι k → (k : K) → U k :=
fun {K : Type} {U ι : K → Type} [(k : K) → AddCommGroup (U k)] (ρ : (k : K) → ι k → U k) (v : (k : K) × ι k) ↦
  Pi.single v.fst (ρ v.fst v.snd)
```

## File `Library/Steps/Printbr.lean`

<a id="def-fuss-rotm"></a>
**`FUSS.rotM`** (line 40). `(β, k) ↦ (β, k + 1)` for a positive root `β` and a colour `k < m`;.

```lean
def FUSS.rotM : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if a.1 ∈ F16.positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (F16.Rphi χ a.1, 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`F16.Rphi`](VERIFY-DEFINITIONS.md#def-f16-rphi).

<a id="def-fuss-compatm"></a>
**`FUSS.CompatM`** (line 44). `-α_i` and `(β, k)` are compatible iff `β` has `α_i`-coefficient `0`, and the relation is invariant under `R_m`. for some `n` and `i`, `R_m^n a = (-α_i, 1)` and the root of `R_m^n b` has `α_i`-coefficient `0`.

```lean
def FUSS.CompatM : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a b : (B →₀ ℝ) × ℕ) ↦
  ∃ (n : ℕ) (i : B), (FUSS.rotM χ m)^[n] a = (-F16.simpleRoot i, 1) ∧ ((FUSS.rotM χ m)^[n] b).1 i = 0
```

Uses: [`FUSS.rotM`](VERIFY-DEFINITIONS-3.md#def-fuss-rotm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-fuss-gammam"></a>
**`FUSS.gammaM`** (line 50). the sets of pairwise compatible coloured labels.

```lean
def FUSS.gammaM : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Finset (Finset ((B →₀ ℝ) × ℕ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {f ∈ (FUSS.labelsM cs m).powerset | ∀ a ∈ f, ∀ b ∈ f, a ≠ b → FUSS.CompatM χ m a b}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`FUSS.CompatM`](VERIFY-DEFINITIONS-3.md#def-fuss-compatm).

<a id="def-fuss-cpfm"></a>
**`FUSS.cpfM`** (line 55). the faces `{(β, k, σ(u) x_β) : (β, k) ∈ f}`, `f` a face of the `m`-cluster complex, `u ∈ W`.

```lean
def FUSS.cpfM : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Finset.image
    (fun (p : Finset ((B →₀ ℝ) × ℕ) × W) ↦
      Finset.image
        (fun (a : (B →₀ ℝ) × ℕ) ↦
          { root := a.1, colour := a.2, pt := ((F16.CoxeterSystem.geometricRepresentation cs) p.2) (F16.xv χ a.1) })
        p.1)
    (FUSS.gammaM χ m ×ˢ Finset.univ)
```

Uses: [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSS.gammaM`](VERIFY-DEFINITIONS-3.md#def-fuss-gammam), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-printbr-fixsp"></a>
**`PRINTBR.fixSp`** (line 106). 

```lean
def PRINTBR.fixSp : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w - LinearMap.id).ker
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-printbr-refllen"></a>
**`PRINTBR.reflLen`** (line 112). the least `k` such that `w` is a product of `k` reflections, a reflection being a conjugate `u s_i u⁻¹` of a simple reflection (Section 2.2).

```lean
def PRINTBR.reflLen : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  sInf {k : ℕ | ∃ (l : List W), l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}
```

<a id="def-printbr-coxc"></a>
**`PRINTBR.coxC`** (line 117). `c_•` is the product of the simple reflections of colour `true` (the class `Π_•`), `c_◦` that of colour `false` (the class `Π_◦`).

```lean
def PRINTBR.coxC : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  χ.prod true * χ.prod false
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-printbr-ncpar"></a>
**`PRINTBR.ncPar`** (line 135). V^π ⊆ V^w}` (Section 2.2), as a set.`.

```lean
def PRINTBR.ncPar : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Set W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (π : W) ↦
  {w : W | PRINTBR.fixSp cs π ≤ PRINTBR.fixSp cs w}
```

Uses: [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp).

<a id="def-printbr-coset"></a>
**`PRINTBR.coset`** (line 139). The left coset `w S := {w y : y ∈ S}`.

```lean
def PRINTBR.coset : {W : Type} → [Group W] → W → Set W → Set W :=
fun {W : Type} [Group W] (w : W) (S : Set W) ↦ {x : W | ∃ y ∈ S, x = w * y}
```

## File `Library/Steps/R3even.lean`

<a id="def-r3even-fut"></a>
**`R3EVEN.fuT`** (line 36). The reflection `T = S R`, `R` first.

```lean
def R3EVEN.fuT : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  R3EVEN.fuS χ m (R3EVEN.fuR χ m v)
```

Uses: [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-r3even-flat"></a>
**`R3EVEN.flat`** (line 42). The flat of a set `A` of roots: the vectors orthogonal to all roots in `A`.

```lean
def R3EVEN.flat : {B : Type} → CoxeterMatrix B → Set (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) :=
fun {B : Type} (M : CoxeterMatrix B) (A : Set (B →₀ ℝ)) ↦
  { carrier := {v : B →₀ ℝ | ∀ r ∈ A, ((F16.CoxeterMatrix.geometricForm M) r) v = 0}, add_mem' := ⋯, zero_mem' := ⋯,
    smul_mem' := ⋯ }
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-r3even-cpfmy"></a>
**`R3EVEN.cpfmY`** (line 54). The faces of `CPF^(m)(W)` with all points in the flat of `A`.

```lean
def R3EVEN.cpfmY : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set (B →₀ ℝ) → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (A : Set (B →₀ ℝ)) ↦
  {t ∈ P1OF.cpfL cs χ m | ∀ v ∈ t, v.pt ∈ R3EVEN.flat M A}
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-r3even-kg"></a>
**`R3EVEN.KG`** (line 58). The orbit complex `K_G(Y, w)` of `v ↦ G (w v)` on the faces in the flat `Y` of `A`: vertices are the minimal stable faces (the orbits that are faces), faces the sets of them with union a face.

```lean
def R3EVEN.KG : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              ℕ →
                (FUSS.FussVtx B → FUSS.FussVtx B) → Set (B →₀ ℝ) → W → Finset (Finset (F16.AtomOf (FUSS.FussVtx B))) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (G : FUSS.FussVtx B → FUSS.FussVtx B) (A : Set (B →₀ ℝ)) (w : W) ↦
  F16.orbitC (R3EVEN.cpfmY cs χ m A) fun (v : FUSS.FussVtx B) ↦ G (R3EVEN.fuAct cs w v)
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`R3EVEN.cpfmY`](VERIFY-DEFINITIONS-3.md#def-r3even-cpfmy), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

## File `Library/Steps/Reduce.lean`

<a id="def-reduce-lam"></a>
**`REDUCE.lam`** (line 143). the factor `2/(h + 2)`.

```lean
def REDUCE.lam : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  2 / (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Reflx.lean`

<a id="def-reflx-isvx"></a>
**`REFLX.IsVx`** (line 92). `v` is the vertex `[x; y]` of `CPF(W)`: the place `x` is the lift number `m` of the label `a` of `v` (the time of `x` is the time of this lift, and `d_x` is its root), and the point of `v` is `(-1)^m y`.

```lean
def REFLX.IsVx : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → (B →₀ ℝ) → F16.CPFVtx B → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (x : ℤ × B) (y : B →₀ ℝ) (v : F16.CPFVtx B) ↦
  FANPLACE.Pl χ x ∧
    v ∈ F16.verts (F16.cpf cs χ) ∧
      ∃ (m : ℤ),
        x.1 = FANCHAR.time χ v.root m ∧
          FANPLACE.dd χ x = ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m v.root) ∧
            v = FANPAIRS.cls v.root m y
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`FANPAIRS.cls`](VERIFY-DEFINITIONS.md#def-fanpairs-cls).

<a id="def-reflx-isisoon"></a>
**`REFLX.IsIsoOn`** (line 105). `Φ` is an isomorphism of the complex `X` with the complex `Y`: it maps the vertices of `X` bijectively onto those of `Y`, and a set of vertices of `X` is a face if and only if its image is a face of `Y`.

```lean
def REFLX.IsIsoOn : {V V' : Type} →
  [LinearOrder V] → [LinearOrder V'] → Finset (Finset V) → Finset (Finset V') → (V → V') → Prop :=
fun {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (Φ : V → V') ↦
  Set.BijOn Φ ↑(F16.verts X) ↑(F16.verts Y) ∧ ∀ s ⊆ F16.verts X, s ∈ X ↔ Finset.image Φ s ∈ Y
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-reflx-isdiag"></a>
**`REFLX.IsDiag`** (line 110). `δ` is an isometry of `V` with `V'` that maps the simple root `α_i` to `α'_(d i)`, and `d(I_t) = I'_(t + e)` for the classes of the two colourings (`e = false` for `0`, `e = true` for `1`).

```lean
def REFLX.IsDiag : (Q Q' : F18.CoxFactor) → Q.B ≃ Q'.B → ((Q.B →₀ ℝ) →ₗ[ℝ] Q'.B →₀ ℝ) → Bool → Prop :=
fun (Q Q' : F18.CoxFactor) (d : Q.B ≃ Q'.B) (δ : (Q.B →₀ ℝ) →ₗ[ℝ] Q'.B →₀ ℝ) (e : Bool) ↦
  (∀ (x y : Q.B →₀ ℝ), FANPLACE.ip Q'.M (δ x) (δ y) = FANPLACE.ip Q.M x y) ∧
    (∀ (i : Q.B), δ (F16.simpleRoot i) = F16.simpleRoot (d i)) ∧
      ∀ (i : Q.B), Q'.chi.colour (d i) = (Q.chi.colour i ^^ e)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-reflx-dmap"></a>
**`REFLX.dmap`** (line 114). The map `z ↦ ζ^e δ z` from `V ⊕ iV` to `V' ⊕ iV'`, with `ζ = exp(iπ/(h + 2))`, `h` the Coxeter number of `W`.

```lean
def REFLX.dmap : (Q Q' : F18.CoxFactor) →
  ((Q.B →₀ ℝ) →ₗ[ℝ] Q'.B →₀ ℝ) → Bool → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) →ₗ[ℝ] (Q'.B →₀ ℝ) × (Q'.B →₀ ℝ) :=
fun (Q Q' : F18.CoxFactor) (δ : (Q.B →₀ ℝ) →ₗ[ℝ] Q'.B →₀ ℝ) (e : Bool) ↦
  ROTCM.rotL Q'.B (Real.pi * ↑e.toNat / (↑Q.chi.order + 2)) ∘ₗ δ.prodMap δ
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-reflx-eb"></a>
**`REFLX.eB`** (line 178). Example 6.11: the vector `e_B` for a set `B` of coordinates.

```lean
def REFLX.eB : Finset (Fin 4) → Fin 3 →₀ ℝ :=
fun (B : Finset (Fin 4)) ↦ ∑ j ∈ B, SXFLAT.u3 j
```

Uses: [`SXFLAT.u3`](VERIFY-DEFINITIONS-3.md#def-sxflat-u3).

<a id="def-reflx-cyc"></a>
**`REFLX.cyc`** (line 181). Example 6.11: the six sets in the cyclic order of the print, `{3}, {3,4}, {4}, {1,2,4}, {1,2}, {1,2,3}`.

```lean
def REFLX.cyc : Fin 6 → Finset (Fin 4) :=
![{2}, {2, 3}, {3}, {0, 1, 3}, {0, 1}, {0, 1, 2}]
```

<a id="def-reflx-at1"></a>
**`REFLX.at1`** (line 184). The atom with the one vertex `v`.

```lean
def REFLX.at1 : {V : Type} → V → F16.AtomOf V :=
fun {V : Type} (v : V) ↦ { val := {v} }
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof).

## File `Library/Steps/Rem1.lean`

<a id="def-rem1-first"></a>
**`REM1.FIRST`** (line 25). 

```lean
def REM1.FIRST : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
          P1OF.IsLabOrd cs χ m ρ →
            (∃! C : Finset ((B →₀ ℝ) × ℕ), P1OF.IsFirst χ m ρ C ∅) ∧
              ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
                P1OF.IsFirst χ m ρ C ∅ →
                  P1OF.Dset χ m ρ C = ∅ ∧
                    Set.BijOn (P1OF.wallR cs (P1OF.lamL χ) C) (↑C) (Set.range F16.simpleRoot) ∧
                      ∀ (z : W) (k : (B →₀ ℝ) × ℕ),
                        k ∈ P1OF.Tset cs χ m ρ C z ↔
                          k ∈ C ∧
                            ∃ (i : B),
                              P1OF.wallR cs (P1OF.lamL χ) C k = F16.simpleRoot i ∧
                                cs.length (z * cs.simple i) < cs.length z
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1OF.wallR`](VERIFY-DEFINITIONS-3.md#def-p1of-wallr), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.Tset`](VERIFY-DEFINITIONS-3.md#def-p1of-tset), [`P1OF.IsFirst`](VERIFY-DEFINITIONS-3.md#def-p1of-isfirst), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-pif"></a>
**`REM1.PIF`** (line 35). `|Π(f)| = n - |f|`, `W_∅ = W`, a simple root in `Φ⁺(f)` is in `Π(f)`.

```lean
def REM1.PIF : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ f ∈ P1OF.gammaP χ m, (P1OF.PiF cs χ f).Finite ∧ (P1OF.PiF cs χ f).ncard + f.card = Fintype.card B) ∧
          (∀ (w : W), w ∈ P1C53B.WF cs χ ∅) ∧
            ∀ (f : Finset ((B →₀ ℝ) × ℕ)) (i : B),
              F16.simpleRoot i ∈ P1OF.PhiP cs χ f → F16.simpleRoot i ∈ P1OF.PiF cs χ f
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C53B.WF`](VERIFY-DEFINITIONS-3.md#def-p1c53b-wf), [`P1OF.PiF`](VERIFY-DEFINITIONS-3.md#def-p1of-pif), [`P1OF.PhiP`](VERIFY-DEFINITIONS-3.md#def-p1of-phip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

<a id="def-rem1-slices"></a>
**`REM1.SLICES`** (line 264). The slices: each positive root lies in exactly one slice.

```lean
def REM1.SLICES : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M → ∀ (χ : F16.Bicolouring cs), ∀ b ∈ F16.positiveRoots cs, ∃! s : ℕ, P1OF.InSlice χ s b
```

Uses: [`P1OF.InSlice`](VERIFY-DEFINITIONS.md#def-p1of-inslice), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-rem1-ties"></a>
**`REM1.TIES`** (line 269). `D(C)` and what is built from it does not depend on the order of the ties.

```lean
def REM1.TIES : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ a ∈ FUSS.labelsM cs m,
            ∀ b ∈ FUSS.labelsM cs m,
              a ≠ b →
                P1OF.pos χ m a = P1OF.pos χ m b →
                  (∃ (w : W) (i : B) (j : B),
                      a.1 = ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) ∧
                        b.1 = ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot j) ∧
                          ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j) = 0) ∧
                    F16.rootRefl cs a.1 * F16.rootRefl cs b.1 = F16.rootRefl cs b.1 * F16.rootRefl cs a.1) ∧
          ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
            P1OF.IsCl χ m C →
              (∀ k ∈ C,
                  ∀ l ∈ FUSS.labelsM cs m,
                    l ≠ k → P1OF.pos χ m l = P1OF.pos χ m k → ¬P1OF.IsCl χ m (insert l (C.erase k))) ∧
                ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
                  P1OF.IsLabOrd cs χ m ρ →
                    (∀ (k : (B →₀ ℝ) × ℕ),
                        k ∈ P1OF.Dset χ m ρ C ↔
                          k ∈ C ∧ ∃ l ∈ FUSS.labelsM cs m, P1OF.IsCl χ m (insert l (C.erase k)) ∧ ρ l < ρ k) ∧
                      (∀ (k : (B →₀ ℝ) × ℕ),
                          k ∈ P1OF.Dset χ m ρ C ↔
                            k ∈ C ∧
                              ∃ l ∈ FUSS.labelsM cs m,
                                P1OF.IsCl χ m (insert l (C.erase k)) ∧ P1OF.pos χ m l < P1OF.pos χ m k) ∧
                        ∀ (ρ' : (B →₀ ℝ) × ℕ → ℕ),
                          P1OF.IsLabOrd cs χ m ρ' →
                            P1OF.Dset χ m ρ C = P1OF.Dset χ m ρ' C ∧
                              (∀ (z : W), P1OF.Tset cs χ m ρ C z = P1OF.Tset cs χ m ρ' C z) ∧
                                (∀ f ∈ P1OF.gammaP χ m, P1L61.uf cs ρ f = P1L61.uf cs ρ' f) ∧
                                  P1T63.piC cs χ m ρ C = P1T63.piC cs χ m ρ' C
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1T63.piC`](VERIFY-DEFINITIONS-3.md#def-p1t63-pic), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`P1OF.Tset`](VERIFY-DEFINITIONS-3.md#def-p1of-tset), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`P1L61.uf`](VERIFY-DEFINITIONS-3.md#def-p1l61-uf), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

<a id="def-rem1-col"></a>
**`REM1.COL`** (line 289). Partners and `col_C`.

```lean
def REM1.COL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
          P1OF.IsCl χ m C →
            ∀ a ∈ C,
              {l : (B →₀ ℝ) × ℕ | l ∈ FUSS.labelsM cs m ∧ l ≠ a ∧ P1OF.IsCl χ m (insert l (C.erase a))}.ncard = m ∧
                ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
                  P1OF.IsLabOrd cs χ m ρ → P1T64.col χ m ρ C a ≤ m ∧ (a ∈ P1OF.Dset χ m ρ C ↔ 1 ≤ P1T64.col χ m ρ C a)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.col`](VERIFY-DEFINITIONS-3.md#def-p1t64-col), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset).

<a id="def-rem1-free"></a>
**`REM1.FREE`** (line 296). The least of the `m + 1` labels that complete a ridge has position at most `h`.

```lean
def REM1.FREE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
          P1OF.IsLabOrd cs χ m ρ →
            ∀ f ∈ P1OF.gammaP χ m,
              f.card + 1 = Fintype.card B →
                {a : (B →₀ ℝ) × ℕ | a ∉ f ∧ P1OF.IsCl χ m (insert a f)}.ncard = m + 1 ∧
                  ∀ a ∉ f,
                    P1OF.IsCl χ m (insert a f) →
                      (∀ l ∉ f, P1OF.IsCl χ m (insert l f) → ρ a ≤ ρ l) → P1OF.pos χ m a ≤ χ.order
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem1-orth"></a>
**`REM1.ORTH`** (line 305). At `m = 1`, a label of `D(C)` before a label outside `D(C)` has an orthogonal root.

```lean
def REM1.ORTH : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
          P1OF.IsLabOrd cs χ m ρ →
            ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
              P1OF.IsCl χ m C →
                ∀ a ∈ P1OF.Dset χ m ρ C,
                  ∀ b ∈ C, b ∉ P1OF.Dset χ m ρ C → ρ a < ρ b → ((F16.CoxeterMatrix.geometricForm M) a.1) b.1 = 0
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset).

<a id="def-rem1-ncface"></a>
**`REM1.NCFACE`** (line 522). The face criterion of the paragraph "The face count".

```lean
def REM1.NCFACE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
          P1OF.IsLabOrd cs χ m ρ →
            (∀ S ⊆ FUSS.labelsM cs m,
                S ∈ P1OF.gammaP χ m ↔
                  F9.reflLength cs (P1L61.uf cs ρ S) = S.card ∧ P1T64.leT cs (P1L61.uf cs ρ S) (P1L61.gam χ)) ∧
              ∀ f ∈ P1OF.gammaP χ m,
                PRINTBR.fixSp cs ((P1L61.uf cs ρ f)⁻¹ * P1L61.gam χ) =
                  Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) (P1L61.uf cs ρ f)⁻¹)
                    (Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (P1SEC2.XF χ f))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp), [`P1SEC2.XF`](VERIFY-DEFINITIONS-3.md#def-p1sec2-xf), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1L61.uf`](VERIFY-DEFINITIONS-3.md#def-p1l61-uf), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap), [`P1T64.leT`](VERIFY-DEFINITIONS-3.md#def-p1t64-let).

<a id="def-rem1-ncnote"></a>
**`REM1.NCNOTE`** (line 533). The statements of the paragraph "Notation" of the noncrossing section and the injectivity of `Fix` on `NC`.

```lean
def REM1.NCNOTE : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
  (∀ (g : W), F9.reflLength cs g + Module.finrank ℝ ↥(PRINTBR.fixSp cs g) = Fintype.card B) ∧
    (∀ (π : W), P1T64.leT cs π (P1L61.gam χ) → P1T64.Nm cs χ 1 π = 1) ∧
      ∀ (π π' : W),
        P1T64.leT cs π (P1L61.gam χ) → P1T64.leT cs π' (P1L61.gam χ) → PRINTBR.fixSp cs π = PRINTBR.fixSp cs π' → π = π'
```

Uses: [`P1T64.Nm`](VERIFY-DEFINITIONS-3.md#def-p1t64-nm), [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.leT`](VERIFY-DEFINITIONS-3.md#def-p1t64-let).

<a id="def-rem1-flats"></a>
**`REM1.FLATS`** (line 542). The paragraph "Flats".

```lean
def REM1.FLATS : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  (∀ (X : Submodule ℝ (B →₀ ℝ)),
      P2T1.IsFlat cs X →
        ∀ (v : B →₀ ℝ),
          v ∈ X ↔
            ∀ (g : W),
              (∀ x ∈ X, ((F16.CoxeterSystem.geometricRepresentation cs) g) x = x) →
                ((F16.CoxeterSystem.geometricRepresentation cs) g) v = v) ∧
    (F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        1 ≤ m →
          ∀ f ∈ P1OF.gammaP χ m,
            P2T1.IsFlat cs (P1SEC2.XF χ f) ∧
              Module.finrank ℝ ↥(P1SEC2.XF χ f) = f.card ∧
                ∀ (X : Submodule ℝ (B →₀ ℝ)),
                  P2T1.IsFlat cs X →
                    ((∃ (u : W),
                        ∀ (g : W),
                          g ∈ P1C53B.WF cs χ f ↔
                            ∀ x ∈ X, ((F16.CoxeterSystem.geometricRepresentation cs) (u⁻¹ * g * u)) x = x) ↔
                      P1SEC2.XF χ f ∈ P1T63.orb cs X))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C53B.WF`](VERIFY-DEFINITIONS-3.md#def-p1c53b-wf), [`P1T63.orb`](VERIFY-DEFINITIONS-3.md#def-p1t63-orb), [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`P1SEC2.XF`](VERIFY-DEFINITIONS-3.md#def-p1sec2-xf), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

<a id="def-rem1-multi"></a>
**`REM1.MULTI`** (line 554). The count of the multichains by the orbit of the first fixed space.

```lean
def REM1.MULTI : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Fintype W] [DecidableEq W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
          P2T1.IsMobius cs μ →
            ∀ (b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ ↥X) → ℕ),
              P1T63.IsExp cs μ b →
                ∀ (X : Submodule ℝ (B →₀ ℝ)),
                  P2T1.IsFlat cs X →
                    ↑{w : Fin m → W |
                            w ∈ P1T64.multichains cs χ m ∧
                              ∀ (i : Fin m), ↑i = 0 → PRINTBR.fixSp cs (w i) ∈ P1T63.orb cs X}.ncard =
                      (∏ i : Fin (Module.finrank ℝ ↥X), (↑m * ↑(P2L2.hC χ) + 1 - ↑(b X i))) /
                        (↑(P2T1.cardN cs X) / ↑(P2T1.cardWX cs X))
```

Uses: [`P2L2.hC`](VERIFY-DEFINITIONS-3.md#def-p2l2-hc), [`P2T1.cardWX`](VERIFY-DEFINITIONS-3.md#def-p2t1-cardwx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1T63.orb`](VERIFY-DEFINITIONS-3.md#def-p1t63-orb), [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp), [`P1T63.IsExp`](VERIFY-DEFINITIONS-3.md#def-p1t63-isexp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T64.multichains`](VERIFY-DEFINITIONS-3.md#def-p1t64-multichains), [`P2T1.IsMobius`](VERIFY-DEFINITIONS-3.md#def-p2t1-ismobius), [`P2T1.cardN`](VERIFY-DEFINITIONS-3.md#def-p2t1-cardn).

<a id="def-rem1-neigh"></a>
**`REM1.NEIGH`** (line 564). Neighbours at `m = 1`.

```lean
def REM1.NEIGH : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (C C' : Finset (B →₀ ℝ)),
  P1APPA.IsClu χ C →
    P1APPA.IsClu χ C' →
      C ≠ C' →
        ∀ a ∈ C,
          ∀ a' ∈ C',
            C.erase a = C'.erase a' →
              P1APPA.g cs χ C a = P1APPA.g cs χ C' a' ∧
                (P1APPA.Before cs χ C C' ∧ ¬P1APPA.Before cs χ C' C ∨
                  P1APPA.Before cs χ C' C ∧ ¬P1APPA.Before cs χ C C')
```

Uses: [`P1APPA.g`](VERIFY-DEFINITIONS-3.md#def-p1appa-g), [`P1APPA.Before`](VERIFY-DEFINITIONS-3.md#def-p1appa-before), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu).

<a id="def-rem1-ymap"></a>
**`REM1.YMAP`** (line 571). The second map from labels to vectors at `m = 1`.

```lean
def REM1.YMAP : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
  (∀ (C : Finset (B →₀ ℝ)),
      P1APPA.IsClu χ C →
        ∀ a ∈ C,
          P1OD3.wallR cs (fun (v : B →₀ ℝ) ↦ -P1APPA.lamb χ (P1APPA.tK χ v)) C a =
              P1APPA.g cs χ (Finset.image (P1APPA.tK χ) C) (P1APPA.tK χ a) ∧
            P1OD3.wallSign cs (fun (v : B →₀ ℝ) ↦ -P1APPA.lamb χ (P1APPA.tK χ v)) C a =
              -P1APPA.e cs χ (Finset.image (P1APPA.tK χ) C) (P1APPA.tK χ a)) ∧
    ∀ (f : Finset (B →₀ ℝ)),
      P1OD3.PiY cs (fun (v : B →₀ ℝ) ↦ -P1APPA.lamb χ (P1APPA.tK χ v)) f =
        P1OD3.PiY cs (P1APPA.lamb χ) (Finset.image (P1APPA.tK χ) f)
```

Uses: [`P1APPA.g`](VERIFY-DEFINITIONS-3.md#def-p1appa-g), [`P1OD3.wallR`](VERIFY-DEFINITIONS-3.md#def-p1od3-wallr), [`P1OD3.PiY`](VERIFY-DEFINITIONS-3.md#def-p1od3-piy), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OD3.wallSign`](VERIFY-DEFINITIONS-3.md#def-p1od3-wallsign), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu), [`P1APPA.e`](VERIFY-DEFINITIONS-3.md#def-p1appa-e), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb), [`P1APPA.tK`](VERIFY-DEFINITIONS-3.md#def-p1appa-tk).

<a id="def-rem1-cost2"></a>
**`REM1.COST2`** (line 583). The removal of two vertices never gives the costar of a face.

```lean
def REM1.COST2 : Prop :=
∀ (V : Type) [inst : DecidableEq V] (Δ : Finset (Finset V)),
  F1.IsComplex Δ → ∀ (u v : V), u ≠ v → {u} ∈ Δ → {v} ∈ Δ → ¬∃ σ ∈ Δ, P1CONN.rem Δ {u, v} = {s ∈ Δ | ¬σ ⊆ s}
```

Uses: [`F1.IsComplex`](VERIFY-DEFINITIONS.md#def-f1-iscomplex), [`P1CONN.rem`](VERIFY-DEFINITIONS-3.md#def-p1conn-rem).

<a id="def-rem1-walls"></a>
**`REM1.WALLS`** (line 959). Walls, coordinates and ranks at `m = 1`.

```lean
def REM1.WALLS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
  (∀ (C : Finset (B →₀ ℝ)),
      P1APPA.IsClu χ C →
        (∀ a ∈ C,
            ∀ (r : B →₀ ℝ),
              (r ∈ F16.positiveRoots cs ∧
                  ∀ b ∈ C, b ≠ a → ((F16.CoxeterMatrix.geometricForm M) r) (P1APPA.lamb χ b) = 0) ↔
                r = P1APPA.g cs χ C a) ∧
          ∀ (v : B →₀ ℝ) (x : (B →₀ ℝ) → ℝ),
            v = ∑ a ∈ C, x a • P1APPA.lamb χ a ↔
              ∀ a ∈ C,
                x a =
                  ((F16.CoxeterMatrix.geometricForm M) (P1APPA.g cs χ C a)) v /
                    ((F16.CoxeterMatrix.geometricForm M) (P1APPA.g cs χ C a)) (P1APPA.lamb χ a)) ∧
    ∀ f ∈ F16.gammaC χ,
      (P1OD3.PiY cs (P1APPA.lamb χ) f).Finite ∧
        (P1OD3.PiY cs (P1APPA.lamb χ) f).ncard + f.card = Fintype.card B ∧
          (∀ (C : Finset (B →₀ ℝ)),
              P1APPA.IsClu χ C →
                f ⊆ C →
                  LinearIndepOn ℝ (P1APPA.g cs χ C) ↑(C \ f) ∧
                    ∀ a ∈ C \ f,
                      P1APPA.g cs χ C a ∈
                        {r : B →₀ ℝ |
                          r ∈ F16.roots cs ∧ ∀ b ∈ f, ((F16.CoxeterMatrix.geometricForm M) r) (P1APPA.lamb χ b) = 0}) ∧
            (∀ (v : B →₀ ℝ),
                v ∈
                    Submodule.span ℝ
                      {r : B →₀ ℝ |
                        r ∈ F16.roots cs ∧ ∀ b ∈ f, ((F16.CoxeterMatrix.geometricForm M) r) (P1APPA.lamb χ b) = 0} ↔
                  ∀ b ∈ f, ((F16.CoxeterMatrix.geometricForm M) v) (P1APPA.lamb χ b) = 0) ∧
              Module.finrank ℝ
                    ↥(Submodule.span ℝ
                        {r : B →₀ ℝ |
                          r ∈ F16.roots cs ∧ ∀ b ∈ f, ((F16.CoxeterMatrix.geometricForm M) r) (P1APPA.lamb χ b) = 0}) +
                  f.card =
                Fintype.card B
```

Uses: [`P1APPA.g`](VERIFY-DEFINITIONS-3.md#def-p1appa-g), [`P1OD3.PiY`](VERIFY-DEFINITIONS-3.md#def-p1od3-piy), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.gammaC`](VERIFY-DEFINITIONS.md#def-f16-gammac), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-rem1-good"></a>
**`REM1.GOOD`** (line 977). The paragraph "The good clusters".

```lean
def REM1.GOOD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        (∀ a ∈ FUSS.labelsM cs m,
            (a.1 ∈ F16.positiveRoots cs ↔ P1OF.pos (P1T51B.swapC χ) m (P1T51B.H χ m a) < m * χ.order) ∧
              (a.1 ∉ F16.positiveRoots cs →
                  P1OF.pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order ∨
                    P1OF.pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order + 1) ∧
                (a.1 ∈ F16.positiveRoots cs →
                  P1OF.lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
                      ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (P1OF.lamL χ a) ∨
                    P1OF.lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
                      -((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (P1OF.lamL χ a))) ∧
          (∀ b ∈ FUSS.labelsM cs m,
              P1OF.pos (P1T51B.swapC χ) m b < m * χ.order →
                ∃ a ∈ FUSS.labelsM cs m, a.1 ∈ F16.positiveRoots cs ∧ P1T51B.H χ m a = b) ∧
            (∀ a ∈ FUSS.labelsM cs m,
                ∀ b ∈ FUSS.labelsM cs m,
                  a.1 ∈ F16.positiveRoots cs →
                    b.1 ∈ F16.positiveRoots cs →
                      (P1OF.pos (P1T51B.swapC χ) m (P1T51B.H χ m a) < P1OF.pos (P1T51B.swapC χ) m (P1T51B.H χ m b) ↔
                        P1OF.pos χ m a < P1OF.pos χ m b)) ∧
              ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
                P1OF.IsLabOrd cs (P1T51B.swapC χ) m ρ →
                  have Good := fun (C : Finset ((B →₀ ℝ) × ℕ)) ↦
                    ∀ b ∈ C, ∃ a ∈ FUSS.labelsM cs m, a.1 ∈ F16.positiveRoots cs ∧ P1T51B.H χ m a = b;
                  (∀ f ∈ P1OF.gammaP χ m,
                      (∀ a ∈ f, a.1 ∈ F16.positiveRoots cs) →
                        ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
                          P1OF.IsFirst (P1T51B.swapC χ) m ρ C (Finset.image (P1T51B.H χ m) f) → Good C) ∧
                    (∀ f ∈ P1OF.gammaP χ m,
                        (∀ a ∈ f, a.1 ∈ F16.positiveRoots cs) →
                          ∃ (C : Finset ((B →₀ ℝ) × ℕ)),
                            P1OF.IsCl χ m C ∧ f ⊆ C ∧ ∀ a ∈ C, a.1 ∈ F16.positiveRoots cs) ∧
                      ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
                        P1OF.IsCl (P1T51B.swapC χ) m C →
                          Good C →
                            (∀ k ∈ C,
                                ∀ l ∈ FUSS.labelsM cs m,
                                  ρ l < ρ k →
                                    P1OF.IsCl (P1T51B.swapC χ) m (insert l (C.erase k)) → Good (insert l (C.erase k))) ∧
                              ∀ (k : (B →₀ ℝ) × ℕ),
                                k ∈ P1OF.Dset (P1T51B.swapC χ) m ρ C ↔
                                  k ∈ C ∧
                                    ∃ l ∈ FUSS.labelsM cs m,
                                      ρ l < ρ k ∧
                                        P1OF.IsCl (P1T51B.swapC χ) m (insert l (C.erase k)) ∧
                                          Good (insert l (C.erase k))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1T51B.H`](VERIFY-DEFINITIONS-3.md#def-p1t51b-h), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`P1OF.IsFirst`](VERIFY-DEFINITIONS-3.md#def-p1of-isfirst), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem1-liftrem"></a>
**`REM1.LIFTREM`** (line 1001). The remarks after the lifting proposition.

```lean
def REM1.LIFTREM : Prop :=
∀ (V : Type) [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ Δ : Finset V)
  (L : Type) (Γ : Finset (Finset L)) [inst_3 : LinearOrder (P1LIFT.Facet Γ)] (y : L → V)
  (D : P1LIFT.Facet Γ → Finset L),
  P1LIFT.IsRootSystem Φ →
    P1LIFT.IsSimpleSystem Φ Δ →
      P1LIFT.IsPure Γ (Module.finrank ℝ V) →
        (∀ (C : P1LIFT.Facet Γ), LinearIndepOn ℝ y ↑C.val ∧ Submodule.span ℝ (y '' ↑C.val) = ⊤) →
          (∀ (C : P1LIFT.Facet Γ), D C ⊆ C.val) →
            (∀ (C : P1LIFT.Facet Γ), ∀ f ⊆ C.val, (∀ (C' : P1LIFT.Facet Γ), f ⊆ C'.val → C ≤ C') ↔ D C ⊆ f) →
              (∀ (C : P1LIFT.Facet Γ),
                  (∀ k ∈ C.val \ D C, (P1LIFT.posPerp Φ Δ y (C.val.erase k)).Nonempty) ∧
                    Finset.image (P1LIFT.wallRoot Φ Δ y C.val) (C.val \ D C) =
                      P1LIFT.simpleRoots (P1LIFT.posPerp Φ Δ y (D C))) →
                (∀ (C : P1LIFT.Facet Γ), (∀ (C' : P1LIFT.Facet Γ), C ≤ C') → D C = ∅) ∧
                  ∀ (C : P1LIFT.Facet Γ),
                    (∀ k ∈ C.val \ D C,
                        (∀ (r : V), r ∈ P1LIFT.posPerp Φ Δ y (C.val.erase k) ↔ r = P1LIFT.wallRoot Φ Δ y C.val k) ∧
                          inner ℝ (P1LIFT.wallRoot Φ Δ y C.val k) (y k) ≠ 0) ∧
                      Set.InjOn (P1LIFT.wallRoot Φ Δ y C.val) ↑(C.val \ D C) ∧
                        (P1LIFT.simpleRoots (P1LIFT.posPerp Φ Δ y (D C))).card + (D C).card = Module.finrank ℝ V
```

Uses: [`P1LIFT.IsPure`](VERIFY-DEFINITIONS-3.md#def-p1lift-ispure), [`P1LIFT.IsRootSystem`](VERIFY-DEFINITIONS-3.md#def-p1lift-isrootsystem), [`P1LIFT.simpleRoots`](VERIFY-DEFINITIONS-3.md#def-p1lift-simpleroots), [`P1LIFT.IsSimpleSystem`](VERIFY-DEFINITIONS-3.md#def-p1lift-issimplesystem), [`P1LIFT.posPerp`](VERIFY-DEFINITIONS-3.md#def-p1lift-posperp), [`P1LIFT.wallRoot`](VERIFY-DEFINITIONS-3.md#def-p1lift-wallroot), [`P1LIFT.Facet`](VERIFY-DEFINITIONS-3.md#def-p1lift-facet).

<a id="def-rem1-lab2"></a>
**`REM1.lab2`** (line 1502). The eight labels of type `A₂`, `m = 2`, in the order of the positions `0, …, 7`: `-α₂, α₁¹, θ¹, α₂¹, α₁², θ², α₂², -α₁` (`a` is node 1, `b` is node 2).

```lean
def REM1.lab2 : {B : Type} → B → B → Fin 8 → (B →₀ ℝ) × ℕ :=
fun {B : Type} (a b : B) ↦
  ![(-F16.simpleRoot b, 1), (F16.simpleRoot a, 1), (F16.simpleRoot a + F16.simpleRoot b, 1), (F16.simpleRoot b, 1),
    (F16.simpleRoot a, 2), (F16.simpleRoot a + F16.simpleRoot b, 2), (F16.simpleRoot b, 2), (-F16.simpleRoot a, 1)]
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-rt3"></a>
**`REM1.rt3`** (line 1507). `α₁, α₂, θ`.

```lean
def REM1.rt3 : {B : Type} → B → B → Fin 3 → B →₀ ℝ :=
fun {B : Type} (a b : B) ↦ ![F16.simpleRoot a, F16.simpleRoot b, F16.simpleRoot a + F16.simpleRoot b]
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-wd6"></a>
**`REM1.wd6`** (line 1510). `1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁`.

```lean
def REM1.wd6 : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → B → B → Fin 6 → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (a b : B) ↦
  ![1, cs.simple a, cs.simple b, cs.simple a * cs.simple b, cs.simple b * cs.simple a,
    cs.simple a * cs.simple b * cs.simple a]
```

<a id="def-rem1-p12"></a>
**`REM1.p12`** (line 1514). The two positions of the labels of the twelve clusters, first and second.

```lean
def REM1.p12 : Fin 12 → Fin 8 :=
![0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6]
```

<a id="def-rem1-q12"></a>
**`REM1.q12`** (line 1516). 

```lean
def REM1.q12 : Fin 12 → Fin 8 :=
![1, 4, 7, 2, 5, 3, 6, 4, 7, 5, 6, 7]
```

<a id="def-rem1-dd12"></a>
**`REM1.dd12`** (line 1518). The positions of the labels of `D(C)`.

```lean
def REM1.dd12 : Fin 12 → Finset (Fin 8) :=
![∅, {4}, {7}, {2}, {5}, {3}, {6}, {3, 4}, {3, 7}, {4, 5}, {5, 6}, {6, 7}]
```

<a id="def-rem1-wr12"></a>
**`REM1.wr12`** (line 1521). The two wall roots, `0 = α₁`, `1 = α₂`, `2 = θ`.

```lean
def REM1.wr12 : Fin 12 → Fin 3 × Fin 3 :=
![(1, 0), (1, 0), (1, 0), (2, 1), (2, 1), (0, 2), (0, 2), (1, 0), (1, 0), (2, 1), (0, 2), (1, 0)]
```

<a id="def-rem1-tt12"></a>
**`REM1.tt12`** (line 1525). The numbers `|T(C, z)|` of the figure with the 72 facets: rows `1, s₁, s₂, s₁s₂, s₂s₁, s₁s₂s₁`.

```lean
def REM1.tt12 : Fin 6 → Fin 12 → ℕ :=
![![0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], ![1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], ![1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2],
  ![1, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2], ![1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]
```

<a id="def-rem1-sh12"></a>
**`REM1.sh12`** (line 1534). The shares of `h`: coefficients of `1, q, q²`.

```lean
def REM1.sh12 : Fin 12 → ℕ × ℕ × ℕ :=
![(1, 4, 1), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 0, 6), (0, 0, 6), (0, 0, 6),
  (0, 0, 6), (0, 0, 6)]
```

<a id="def-rem1-co12"></a>
**`REM1.co12`** (line 1538). `col_C` of the two labels.

```lean
def REM1.co12 : Fin 12 → ℕ × ℕ :=
![(0, 0), (0, 1), (0, 2), (0, 1), (0, 2), (0, 1), (0, 2), (1, 1), (1, 2), (1, 2), (1, 2), (2, 2)]
```

<a id="def-rem1-de12"></a>
**`REM1.de12`** (line 1542). `(δ₀, δ₁, δ₂)` as indices of `wd6`: `γ = s₂s₁` is 4, `t_θ = s₁s₂s₁` is 5.

```lean
def REM1.de12 : Fin 12 → Fin 6 × Fin 6 × Fin 6 :=
![(4, 0, 0), (2, 1, 0), (2, 0, 1), (1, 5, 0), (1, 0, 5), (5, 2, 0), (5, 0, 2), (0, 4, 0), (0, 2, 1), (0, 1, 5),
  (0, 5, 2), (0, 0, 4)]
```

<a id="def-rem1-pi12"></a>
**`REM1.pi12`** (line 1546). `(π₁, π₂)` as indices of `wd6`.

```lean
def REM1.pi12 : Fin 12 → Fin 6 × Fin 6 :=
![(4, 4), (2, 4), (2, 2), (1, 4), (1, 1), (5, 4), (5, 5), (0, 4), (0, 2), (0, 1), (0, 5), (0, 0)]
```

<a id="def-rem1-nn6"></a>
**`REM1.nn6`** (line 1550). `N₂` on the six elements.

```lean
def REM1.nn6 : Fin 6 → ℕ :=
![5, 2, 2, 0, 1, 2]
```

<a id="def-rem1-tab2"></a>
**`REM1.TAB2`** (line 1553). The tables of the example `A₂`, `m = 2`, `J = {1}`, `K = {2}`.

```lean
def REM1.TAB2 : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  a ≠ b →
    (∀ (t : B), t = a ∨ t = b) →
      χ.colour a = true →
        χ.colour b = false →
          M.M a b = 3 →
            ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
              P1OF.IsLabOrd cs χ 2 ρ →
                have L := REM1.lab2 a b;
                have w := REM1.wd6 cs a b;
                have c := fun (i : Fin 12) ↦ {L (REM1.p12 i), L (REM1.q12 i)};
                χ.order = 3 ∧
                  Function.Bijective w ∧
                    P1L61.gam χ = w 4 ∧
                      F16.rootRefl cs (F16.simpleRoot a + F16.simpleRoot b) = w 5 ∧
                        (Function.Injective L ∧
                            FUSS.labelsM cs 2 = Finset.image L Finset.univ ∧ ∀ (i : Fin 8), P1OF.pos χ 2 (L i) = ↑i) ∧
                          (Function.Injective c ∧
                              (∀ (C : Finset ((B →₀ ℝ) × ℕ)), P1OF.IsCl χ 2 C ↔ ∃ (i : Fin 12), C = c i) ∧
                                ∀ (i j : Fin 12), P1OF.lexLt ρ (c i) (c j) ↔ i < j) ∧
                            (∀ (i : Fin 12),
                                P1OF.Dset χ 2 ρ (c i) = Finset.image L (REM1.dd12 i) ∧
                                  P1OF.wallR cs (P1OF.lamL χ) (c i) (L (REM1.p12 i)) = REM1.rt3 a b (REM1.wr12 i).1 ∧
                                    P1OF.wallR cs (P1OF.lamL χ) (c i) (L (REM1.q12 i)) = REM1.rt3 a b (REM1.wr12 i).2 ∧
                                      (∀ (k : Fin 6), (P1OF.Tset cs χ 2 ρ (c i) (w k)).card = REM1.tt12 k i) ∧
                                        ({k : Fin 6 | REM1.tt12 k i = 0}.card, {k : Fin 6 | REM1.tt12 k i = 1}.card,
                                            {k : Fin 6 | REM1.tt12 k i = 2}.card) =
                                          REM1.sh12 i) ∧
                              (∀ (i : Fin 12),
                                  (P1T64.col χ 2 ρ (c i) (L (REM1.p12 i)), P1T64.col χ 2 ρ (c i) (L (REM1.q12 i))) =
                                      REM1.co12 i ∧
                                    P1T64.del χ 2 ρ (c i) 0 = w (REM1.de12 i).1 ∧
                                      P1T64.del χ 2 ρ (c i) 1 = w (REM1.de12 i).2.1 ∧
                                        P1T64.del χ 2 ρ (c i) 2 = w (REM1.de12 i).2.2 ∧
                                          P1L61.gam χ * (P1L61.uf cs ρ (P1T64.Cge χ 2 ρ (c i) 1))⁻¹ =
                                              w (REM1.pi12 i).1 ∧
                                            P1L61.gam χ * (P1L61.uf cs ρ (P1T64.Cge χ 2 ρ (c i) 2))⁻¹ =
                                                w (REM1.pi12 i).2 ∧
                                              P1T63.piC cs χ 2 ρ (c i) = w (REM1.pi12 i).1) ∧
                                (∀ (k : Fin 6), F9.reflLength cs (w k) = ![0, 1, 1, 2, 2, 1] k) ∧
                                  (∀ (k : Fin 6), P1T64.leT cs (w k) (P1L61.gam χ) ↔ k ≠ 3) ∧
                                    ∀ (k : Fin 6), k ≠ 3 → P1T64.Nm cs χ 2 (w k) = REM1.nn6 k
```

Uses: [`P1T64.Nm`](VERIFY-DEFINITIONS-3.md#def-p1t64-nm), [`REM1.de12`](VERIFY-DEFINITIONS-3.md#def-rem1-de12), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REM1.wr12`](VERIFY-DEFINITIONS-3.md#def-rem1-wr12), [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`REM1.p12`](VERIFY-DEFINITIONS-3.md#def-rem1-p12), [`REM1.q12`](VERIFY-DEFINITIONS-3.md#def-rem1-q12), [`P1T64.del`](VERIFY-DEFINITIONS-3.md#def-p1t64-del), [`REM1.wd6`](VERIFY-DEFINITIONS-3.md#def-rem1-wd6), [`P1T64.Cge`](VERIFY-DEFINITIONS-3.md#def-p1t64-cge), [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1OF.lexLt`](VERIFY-DEFINITIONS-3.md#def-p1of-lexlt), [`REM1.nn6`](VERIFY-DEFINITIONS-3.md#def-rem1-nn6), [`P1T63.piC`](VERIFY-DEFINITIONS-3.md#def-p1t63-pic), [`P1OF.wallR`](VERIFY-DEFINITIONS-3.md#def-p1of-wallr), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`REM1.sh12`](VERIFY-DEFINITIONS-3.md#def-rem1-sh12), [`P1T64.col`](VERIFY-DEFINITIONS-3.md#def-p1t64-col), [`REM1.lab2`](VERIFY-DEFINITIONS-3.md#def-rem1-lab2), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`P1OF.Tset`](VERIFY-DEFINITIONS-3.md#def-p1of-tset), [`REM1.rt3`](VERIFY-DEFINITIONS-3.md#def-rem1-rt3), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`REM1.co12`](VERIFY-DEFINITIONS-3.md#def-rem1-co12), [`P1L61.uf`](VERIFY-DEFINITIONS-3.md#def-p1l61-uf), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`REM1.pi12`](VERIFY-DEFINITIONS-3.md#def-rem1-pi12), [`REM1.dd12`](VERIFY-DEFINITIONS-3.md#def-rem1-dd12), [`REM1.tt12`](VERIFY-DEFINITIONS-3.md#def-rem1-tt12), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order), [`P1T64.leT`](VERIFY-DEFINITIONS-3.md#def-p1t64-let).

<a id="def-rem1-rt5"></a>
**`REM1.rt5`** (line 2001). The five almost positive roots of type `A₂` in the order of the positions `0, …, 4`: `-α₂, α₁, θ, α₂, -α₁`.

```lean
def REM1.rt5 : {B : Type} → B → B → Fin 5 → B →₀ ℝ :=
fun {B : Type} (a b : B) ↦
  ![-F16.simpleRoot b, F16.simpleRoot a, F16.simpleRoot a + F16.simpleRoot b, F16.simpleRoot b, -F16.simpleRoot a]
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-p5"></a>
**`REM1.p5`** (line 2005). The five clusters in the order of the figure: `{-α₁, α₂}, {-α₁, -α₂}, {θ, α₂}, {α₁, θ}, {α₁, -α₂}`.

```lean
def REM1.p5 : Fin 5 → Fin 5 :=
![4, 4, 2, 1, 1]
```

<a id="def-rem1-q5"></a>
**`REM1.q5`** (line 2007). 

```lean
def REM1.q5 : Fin 5 → Fin 5 :=
![3, 0, 3, 2, 0]
```

<a id="def-rem1-dd5"></a>
**`REM1.dd5`** (line 2009). 

```lean
def REM1.dd5 : Fin 5 → Finset (Fin 5) :=
![∅, {0}, {2}, {1}, {1, 0}]
```

<a id="def-rem1-sh5"></a>
**`REM1.sh5`** (line 2011). The shares of `h`: coefficients of `1, q, q²`.

```lean
def REM1.sh5 : Fin 5 → ℕ × ℕ × ℕ :=
![(1, 4, 1), (0, 3, 3), (0, 3, 3), (0, 3, 3), (0, 0, 6)]
```

<a id="def-rem1-isa2"></a>
**`REM1.IsA2`** (line 2014). The type `A₂` with `J = {a}`, `K = {b}`.

```lean
def REM1.IsA2 : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → B → B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (a b : B) ↦
  a ≠ b ∧ (∀ (t : B), t = a ∨ t = b) ∧ χ.colour a = true ∧ χ.colour b = false ∧ M.M a b = 3
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rem1-iswts"></a>
**`REM1.IsWts`** (line 2018). `ω₁, ω₂` are the fundamental weights.

```lean
def REM1.IsWts : {B : Type} → CoxeterMatrix B → B → B → (B →₀ ℝ) → (B →₀ ℝ) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (a b : B) (ω₁ ω₂ : B →₀ ℝ) ↦
  2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot a)) ω₁ = 1 ∧
    2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot b)) ω₁ = 0 ∧
      2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot a)) ω₂ = 0 ∧
        2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot b)) ω₂ = 1
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-plane"></a>
**`REM1.PLANE`** (line 2023). The proof in type `A₂`, in the plane, `m = 1`.

```lean
def REM1.PLANE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  REM1.IsA2 χ a b →
    have R := REM1.rt5 a b;
    have w := REM1.wd6 cs a b;
    have c := fun (i : Fin 5) ↦ {R (REM1.p5 i), R (REM1.q5 i)};
    (∃ (ω₁ : B →₀ ℝ) (ω₂ : B →₀ ℝ), REM1.IsWts M a b ω₁ ω₂) ∧
      (∀ (ω₁ ω₂ : B →₀ ℝ),
          REM1.IsWts M a b ω₁ ω₂ →
            (P1APPA.lamb χ (F16.simpleRoot a) = ω₁ ∧
                P1APPA.lamb χ (-F16.simpleRoot b) = ω₂ ∧
                  P1APPA.lamb χ (-F16.simpleRoot a) = -ω₁ ∧
                    P1APPA.lamb χ (F16.simpleRoot b) = -ω₂ ∧
                      P1APPA.lamb χ (F16.simpleRoot a + F16.simpleRoot b) = ω₁ - ω₂) ∧
              (-P1APPA.lamb χ (P1APPA.tK χ (F16.simpleRoot a)) = ω₂ - ω₁ ∧
                  -P1APPA.lamb χ (P1APPA.tK χ (F16.simpleRoot a + F16.simpleRoot b)) = -ω₁ ∧
                    -P1APPA.lamb χ (P1APPA.tK χ (F16.simpleRoot b)) = -ω₂) ∧
                (∀ (i : Fin 5),
                    i ≠ 1 →
                      ∃ (k : Fin 6),
                        Finset.image (P1APPA.lamb χ) (c i) =
                          {((F16.CoxeterSystem.geometricRepresentation cs) (w k)) ω₁,
                            ((F16.CoxeterSystem.geometricRepresentation cs) (w k)) ω₂}) ∧
                  (∃ (k : Fin 6),
                      {-ω₁, ω₂ - ω₁} =
                        {((F16.CoxeterSystem.geometricRepresentation cs) (w k)) ω₁,
                          ((F16.CoxeterSystem.geometricRepresentation cs) (w k)) ω₂}) ∧
                    ∃ (k : Fin 6),
                      {ω₂ - ω₁, ω₂} =
                        {((F16.CoxeterSystem.geometricRepresentation cs) (w k)) ω₁,
                          ((F16.CoxeterSystem.geometricRepresentation cs) (w k)) ω₂}) ∧
        (Function.Injective c ∧ ∀ (C : Finset (B →₀ ℝ)), P1APPA.IsClu χ C ↔ ∃ (i : Fin 5), C = c i) ∧
          (∀ (i : Fin 5),
              P1APPA.D1 cs χ (c i) = Finset.image R (REM1.dd5 i) ∧
                ({k : Fin 6 | (P1APPA.tset cs χ (c i) (w k)).card = 0}.card,
                    {k : Fin 6 | (P1APPA.tset cs χ (c i) (w k)).card = 1}.card,
                    {k : Fin 6 | (P1APPA.tset cs χ (c i) (w k)).card = 2}.card) =
                  REM1.sh5 i) ∧
            (∀ (i j : Fin 5), P1APPA.Before cs χ (c i) (c j) → i < j) ∧
              (∀ (C : Finset (B →₀ ℝ)), (P1APPA.IsClu χ C ∧ ∀ x ∈ C, x ∈ F16.positiveRoots cs) ↔ C = c 2 ∨ C = c 3) ∧
                P1APPA.D1p cs χ (c 2) = ∅ ∧ P1APPA.D1p cs χ (c 3) = {F16.simpleRoot a}
```

Uses: [`REM1.sh5`](VERIFY-DEFINITIONS-3.md#def-rem1-sh5), [`REM1.IsA2`](VERIFY-DEFINITIONS-3.md#def-rem1-isa2), [`P1APPA.Before`](VERIFY-DEFINITIONS-3.md#def-p1appa-before), [`REM1.q5`](VERIFY-DEFINITIONS-3.md#def-rem1-q5), [`P1APPA.D1`](VERIFY-DEFINITIONS-3.md#def-p1appa-d1), [`REM1.wd6`](VERIFY-DEFINITIONS-3.md#def-rem1-wd6), [`REM1.dd5`](VERIFY-DEFINITIONS-3.md#def-rem1-dd5), [`REM1.rt5`](VERIFY-DEFINITIONS-3.md#def-rem1-rt5), [`P1APPA.D1p`](VERIFY-DEFINITIONS-3.md#def-p1appa-d1p), [`P1APPA.tset`](VERIFY-DEFINITIONS-3.md#def-p1appa-tset), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REM1.p5`](VERIFY-DEFINITIONS-3.md#def-rem1-p5), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu), [`REM1.IsWts`](VERIFY-DEFINITIONS-3.md#def-rem1-iswts), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`P1APPA.tK`](VERIFY-DEFINITIONS-3.md#def-p1appa-tk).

<a id="def-rem1-kjex"></a>
**`REM1.KJEX`** (line 2477). The example of the positive part in the colouring `(K, J)`, type `A₂`, `m = 1`; and the values `π(C')` and the elements of full support of the paragraph "The positive part".

```lean
def REM1.KJEX : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  REM1.IsA2 χ a b →
    ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
      P1OF.IsLabOrd cs (P1T51B.swapC χ) 1 ρ →
        have κ := P1T51B.swapC χ;
        have α₁ := F16.simpleRoot a;
        have α₂ := F16.simpleRoot b;
        have θ := F16.simpleRoot a + F16.simpleRoot b;
        have w := REM1.wd6 cs a b;
        have H := P1T51B.H χ 1;
        have G₁ := {(-α₁, 1), (α₂, 1)};
        have G₂ := {(α₂, 1), (θ, 1)};
        (FUSS.labelsM cs 1 = {(-α₁, 1), (α₂, 1), (θ, 1), (α₁, 1), (-α₂, 1)} ∧
            P1OF.pos κ 1 (-α₁, 1) = 0 ∧
              P1OF.pos κ 1 (α₂, 1) = 1 ∧
                P1OF.pos κ 1 (θ, 1) = 2 ∧ P1OF.pos κ 1 (α₁, 1) = 3 ∧ P1OF.pos κ 1 (-α₂, 1) = 4) ∧
          (∀ (ω₁ ω₂ : B →₀ ℝ), REM1.IsWts M a b ω₁ ω₂ → ∀ (v : B →₀ ℝ), P1OF.lamL κ (v, 1) = v b • ω₂ - v a • ω₁) ∧
            (H (α₁, 1) = (-α₁, 1) ∧ H (θ, 1) = (α₂, 1) ∧ H (α₂, 1) = (θ, 1)) ∧
              (∀ (C : Finset ((B →₀ ℝ) × ℕ)),
                  (P1OF.IsCl χ 1 C ∧ ∀ x ∈ C, x.1 ∈ F16.positiveRoots cs) ↔
                    C = {(α₁, 1), (θ, 1)} ∨ C = {(θ, 1), (α₂, 1)}) ∧
                (P1OF.IsCl κ 1 G₁ ∧ P1OF.IsCl κ 1 G₂) ∧
                  (P1OF.Dset κ 1 ρ G₁ = ∅ ∧
                      P1OF.wallR cs (P1OF.lamL κ) G₁ (-α₁, 1) = α₁ ∧ P1OF.wallR cs (P1OF.lamL κ) G₁ (α₂, 1) = α₂) ∧
                    (P1OF.Dset κ 1 ρ G₂ = {(θ, 1)} ∧
                        P1OF.wallR cs (P1OF.lamL κ) G₂ (α₂, 1) = θ ∧ P1OF.wallR cs (P1OF.lamL κ) G₂ (θ, 1) = α₁) ∧
                      (({k : Fin 6 | (P1OF.Tset cs κ 1 ρ G₁ (w k)).card = 0}.card,
                              {k : Fin 6 | (P1OF.Tset cs κ 1 ρ G₁ (w k)).card = 1}.card,
                              {k : Fin 6 | (P1OF.Tset cs κ 1 ρ G₁ (w k)).card = 2}.card) =
                            (1, 4, 1) ∧
                          ({k : Fin 6 | (P1OF.Tset cs κ 1 ρ G₂ (w k)).card = 0}.card,
                              {k : Fin 6 | (P1OF.Tset cs κ 1 ρ G₂ (w k)).card = 1}.card,
                              {k : Fin 6 | (P1OF.Tset cs κ 1 ρ G₂ (w k)).card = 2}.card) =
                            (0, 3, 3)) ∧
                        (P1L61.gam κ = cs.simple a * cs.simple b ∧
                            P1T63.piC cs κ 1 ρ G₁ = cs.simple a * cs.simple b ∧ P1T63.piC cs κ 1 ρ G₂ = cs.simple b) ∧
                          ∀ (x : W),
                            (P1T64.leT cs x (P1L61.gam κ) ∧
                                ∀ (i : B), x ∉ Subgroup.closure (cs.simple '' {j : B | j ≠ i})) ↔
                              x = cs.simple a * cs.simple b ∨ x = F16.rootRefl cs θ
```

Uses: [`REM1.IsA2`](VERIFY-DEFINITIONS-3.md#def-rem1-isa2), [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1T51B.H`](VERIFY-DEFINITIONS-3.md#def-p1t51b-h), [`REM1.wd6`](VERIFY-DEFINITIONS-3.md#def-rem1-wd6), [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1T63.piC`](VERIFY-DEFINITIONS-3.md#def-p1t63-pic), [`P1OF.wallR`](VERIFY-DEFINITIONS-3.md#def-p1of-wallr), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`P1OF.Tset`](VERIFY-DEFINITIONS-3.md#def-p1of-tset), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`REM1.IsWts`](VERIFY-DEFINITIONS-3.md#def-rem1-iswts), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`P1T64.leT`](VERIFY-DEFINITIONS-3.md#def-p1t64-let).

<a id="def-rem1-twex"></a>
**`REM1.TWEX`** (line 2507). The example after the theorem on prescribed vertices: the vertex `σ = (-α₂, ω₂)` in type `A₂`, `m = 1`.

```lean
def REM1.TWEX : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  REM1.IsA2 χ a b →
    ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
      P1OF.IsLabOrd cs χ 1 ρ →
        ∀ (ω₁ ω₂ : B →₀ ℝ),
          REM1.IsWts M a b ω₁ ω₂ →
            have α₁ := F16.simpleRoot a;
            have α₂ := F16.simpleRoot b;
            have s₁ := cs.simple a;
            have s₂ := cs.simple b;
            have C₁ := {(-α₂, 1), (α₁, 1)};
            have C₂ := {(-α₂, 1), (-α₁, 1)};
            P1OF.lamL χ (-α₂, 1) = ω₂ ∧
              (∀ x ∈ FUSS.labelsM cs 1, x ≠ (-α₂, 1) → (P1OF.CompatP χ 1 (-α₂, 1) x ↔ x = (α₁, 1) ∨ x = (-α₁, 1))) ∧
                (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (z : W),
                    P1OF.IsCl χ 1 C →
                      ({ root := -α₂, colour := 1, pt := ω₂ } ∈ P1OF.pf χ C z ↔ (C = C₁ ∨ C = C₂) ∧ (z = 1 ∨ z = s₁))) ∧
                  (P1OF.IsCl χ 1 C₁ ∧ P1OF.IsCl χ 1 C₂) ∧
                    ((-α₂, 1) ∉ P1OF.Dset χ 1 ρ C₁ ∧
                        (-α₂, 1) ∉ P1OF.Dset χ 1 ρ C₂ ∧
                          P1OF.wallR cs (P1OF.lamL χ) C₁ (-α₂, 1) = α₂ ∧ P1OF.wallR cs (P1OF.lamL χ) C₂ (-α₂, 1) = α₂) ∧
                      (((F16.CoxeterSystem.geometricRepresentation cs) (s₂ * s₁)⁻¹) (-ω₂) = α₁ + α₂ - ω₂ ∧
                          α₁ + α₂ - ω₂ = ω₁) ∧
                        (((F16.CoxeterSystem.geometricRepresentation cs) (s₁ * s₂ * 1)) α₂ = -(α₁ + α₂) ∧
                            ((F16.CoxeterSystem.geometricRepresentation cs) (s₁ * s₂ * s₁)) α₂ = -α₁) ∧
                          ∀ (C : Finset ((B →₀ ℝ) × ℕ)),
                            C = C₁ ∨ C = C₂ →
                              ∀ (z : W), z = 1 ∨ z = s₁ → (-α₂, 1) ∈ P1OF.Tset cs χ 1 ρ C ((s₂ * s₁)⁻¹ * z)
```

Uses: [`REM1.IsA2`](VERIFY-DEFINITIONS-3.md#def-rem1-isa2), [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1OF.wallR`](VERIFY-DEFINITIONS-3.md#def-p1of-wallr), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`P1OF.pf`](VERIFY-DEFINITIONS.md#def-p1of-pf), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`P1OF.Tset`](VERIFY-DEFINITIONS-3.md#def-p1of-tset), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`REM1.IsWts`](VERIFY-DEFINITIONS-3.md#def-rem1-iswts), [`P1OF.CompatP`](VERIFY-DEFINITIONS.md#def-p1of-compatp), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-facts"></a>
**`REM1.FACTS`** (line 2903). The three elementary facts on the reflection length.

```lean
def REM1.FACTS : Prop :=
∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Finite W] (cs : CoxeterSystem M W),
  (∀ (x y z : W),
      P1T64.leT cs x y → y = x * z → F9.reflLength cs x + F9.reflLength cs z = F9.reflLength cs y → P1T64.leT cs z y) ∧
    (∀ (l : List (B →₀ ℝ)),
        (∀ r ∈ l, r ∈ F16.roots cs) →
          F9.reflLength cs (List.map (F16.rootRefl cs) l).prod = l.length →
            (LinearIndependent ℝ fun (i : Fin l.length) ↦ l.get i) ∧ (List.map (F16.rootRefl cs) l).Nodup) ∧
      ∀ (x y : W) (i : B), x * y = x * cs.simple i * x⁻¹ * (x * (cs.simple i * y))
```

Uses: [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`P1T64.leT`](VERIFY-DEFINITIONS-3.md#def-p1t64-let).

<a id="def-rem1-tl"></a>
**`REM1.tl`** (line 2911). The number of factors in a shortest product of transpositions: the reflection length of `S₄`.

```lean
def REM1.tl : Equiv.Perm (Fin 4) → ℕ :=
fun (π : Equiv.Perm (Fin 4)) ↦
  sInf {k : ℕ | ∃ (l : List (Equiv.Perm (Fin 4))), l.length = k ∧ (∀ t ∈ l, t.IsSwap) ∧ l.prod = π}
```

<a id="def-rem1-fixs"></a>
**`REM1.fixS`** (line 2915). The hyperplane `x₁ + x₂ + x₃ + x₄ = 0` and in it the fixed space of a permutation; positions `1, …, 4` are `0, …, 3`.

```lean
def REM1.fixS : Equiv.Perm (Fin 4) → Set (Fin 4 → ℝ) :=
fun (π : Equiv.Perm (Fin 4)) ↦ {x : Fin 4 → ℝ | ∑ i : Fin 4, x i = 0 ∧ ∀ (i : Fin 4), x (π i) = x i}
```

<a id="def-rem1-flats-2"></a>
**`REM1.flatS`** (line 2918). A flat: an intersection of the hyperplanes `x_i = x_j`, `(i, j) ∈ A`.

```lean
def REM1.flatS : Set (Fin 4 × Fin 4) → Set (Fin 4 → ℝ) :=
fun (A : Set (Fin 4 × Fin 4)) ↦ {x : Fin 4 → ℝ | ∑ i : Fin 4, x i = 0 ∧ ∀ p ∈ A, x p.1 = x p.2}
```

<a id="def-rem1-flat4"></a>
**`REM1.FLAT4`** (line 2921). The example of the paragraph "Flat by flat": `W = S₄`, `s_i = (i, i+1)`; `γ = c_K c_J` for the two colourings is `s₂ s₁ s₃` or `s₁ s₃ s₂`.

```lean
def REM1.FLAT4 : Prop :=
∀ (γ : Equiv.Perm (Fin 4)),
  γ = Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) ∨ γ = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 →
    have NC := fun (π : Equiv.Perm (Fin 4)) ↦ REM1.tl π + REM1.tl (π⁻¹ * γ) = REM1.tl γ;
    have π₀ := Equiv.swap 0 3 * Equiv.swap 1 2;
    have X₀ := {x : Fin 4 → ℝ | ∑ i : Fin 4, x i = 0 ∧ x 0 = x 3 ∧ x 1 = x 2};
    (REM1.tl γ = 3 ∧
        (∀ (i : Fin 4), γ (γ (γ (γ i))) = i) ∧
          (γ 0 = 2 ∧ γ 2 = 3 ∧ γ 3 = 1 ∧ γ 1 = 0 ∨ γ 0 = 1 ∧ γ 1 = 3 ∧ γ 3 = 2 ∧ γ 2 = 0)) ∧
      (∀ (t : Equiv.Perm (Fin 4)), t.IsSwap → NC t ∧ REM1.tl (t * γ) = 2) ∧
        (∀ (x : Equiv.Perm (Fin 4)), NC x → NC (x⁻¹ * γ) ∧ REM1.tl (x⁻¹ * γ) = 3 - REM1.tl x) ∧
          ({π : Equiv.Perm (Fin 4) | NC π ∧ REM1.tl π = 0}.ncard = 1 ∧
              {π : Equiv.Perm (Fin 4) | NC π ∧ REM1.tl π = 1}.ncard = 6 ∧
                {π : Equiv.Perm (Fin 4) | NC π ∧ REM1.tl π = 2}.ncard = 6 ∧
                  {π : Equiv.Perm (Fin 4) | NC π ∧ REM1.tl π = 3}.ncard = 1 ∧
                    {π : Equiv.Perm (Fin 4) | NC π}.ncard = 14) ∧
            {X : Set (Fin 4 → ℝ) | ∃ (A : Set (Fin 4 × Fin 4)), X = REM1.flatS A}.ncard = 15 ∧
              (REM1.tl (π₀⁻¹ * γ) = 3 ∧ ¬NC π₀) ∧
                (X₀ = REM1.fixS π₀ ∧
                    (∀ (π : Equiv.Perm (Fin 4)), REM1.fixS π = X₀ → π = π₀) ∧
                      ∃ (A : Set (Fin 4 × Fin 4)), X₀ = REM1.flatS A) ∧
                  ∀ (A : Set (Fin 4 × Fin 4)),
                    (¬∃ (π : Equiv.Perm (Fin 4)), NC π ∧ REM1.fixS π = REM1.flatS A) ↔ REM1.flatS A = X₀
```

Uses: [`REM1.tl`](VERIFY-DEFINITIONS-3.md#def-rem1-tl), [`REM1.fixS`](VERIFY-DEFINITIONS-3.md#def-rem1-fixs), [`REM1.flatS`](VERIFY-DEFINITIONS-3.md#def-rem1-flats-2).

<a id="def-rem1-uniq"></a>
**`REM1.UNIQ`** (line 3195). the relation of the text is invariant under the rotation `R`, it obeys the rule for the labels `-α_i`, every `R`-orbit of labels meets the labels `-α_i`, and each relation on the labels with the first two properties is the relation of the text on every pair of different labels.

```lean
def REM1.UNIQ : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ),
  F16.IsIrreducible M →
    1 ≤ m →
      (∀ a ∈ FUSS.labelsM cs m,
          P1OF.rotP χ m a ∈ FUSS.labelsM cs m ∧ ∃ (n : ℕ) (i : B), (P1OF.rotP χ m)^[n] a = (-F16.simpleRoot i, 1)) ∧
        (∀ a ∈ FUSS.labelsM cs m,
            ∀ b ∈ FUSS.labelsM cs m, P1OF.CompatP χ m (P1OF.rotP χ m a) (P1OF.rotP χ m b) ↔ P1OF.CompatP χ m a b) ∧
          (∀ (i : B),
              ∀ b ∈ FUSS.labelsM cs m,
                b ≠ (-F16.simpleRoot i, 1) → (P1OF.CompatP χ m (-F16.simpleRoot i, 1) b ↔ b.1 i = 0)) ∧
            ∀ (S : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop),
              (∀ a ∈ FUSS.labelsM cs m, ∀ b ∈ FUSS.labelsM cs m, S (P1OF.rotP χ m a) (P1OF.rotP χ m b) ↔ S a b) →
                (∀ (i : B),
                    ∀ b ∈ FUSS.labelsM cs m, b ≠ (-F16.simpleRoot i, 1) → (S (-F16.simpleRoot i, 1) b ↔ b.1 i = 0)) →
                  ∀ a ∈ FUSS.labelsM cs m, ∀ b ∈ FUSS.labelsM cs m, a ≠ b → (S a b ↔ P1OF.CompatP χ m a b)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1OF.rotP`](VERIFY-DEFINITIONS.md#def-p1of-rotp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`P1OF.CompatP`](VERIFY-DEFINITIONS.md#def-p1of-compatp), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-appfacts"></a>
**`REM1.APPFACTS`** (line 3275). the lines of `A^X` for `dim X = 2` are the `X ∩ H`, `H` a reflecting hyperplane that does not contain `X`.

```lean
def REM1.APPFACTS : Prop :=
(∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
    P2T1.IsMobius cs μ →
      ∀ (X : Submodule ℝ (B →₀ ℝ)),
        P2T1.IsFlat cs X →
          (Module.finrank ℝ ↥X = 0 → ∀ (t : ℤ), P2T1.chiX cs μ X t = 1) ∧
            (Module.finrank ℝ ↥X = 1 → ∀ (t : ℤ), P2T1.chiX cs μ X t = t - 1) ∧
              (Module.finrank ℝ ↥X = 2 →
                ∃ (N : ℕ),
                  N =
                      {L : Submodule ℝ (B →₀ ℝ) |
                          ∃ (s : W), cs.IsReflection s ∧ ¬X ≤ PRINTBR.fixSp cs s ∧ L = X ⊓ PRINTBR.fixSp cs s}.ncard ∧
                    2 ≤ N ∧
                      ∀ (t : ℤ),
                        P2T1.chiX cs μ X t = t ^ 2 - ↑N * t + ↑N - 1 ∧ P2T1.chiX cs μ X t = (t - 1) * (t - (↑N - 1)))) ∧
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Fintype W] [DecidableEq W]
      (cs : CoxeterSystem M W),
      F16.IsIrreducible M →
        ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
          P2T1.IsMobius cs μ →
            ∀ (X : Submodule ℝ (B →₀ ℝ)),
              P2T1.IsFlat cs X → ∀ t < 0, 0 < (-1) ^ Module.finrank ℝ ↥X * P2T1.chiX cs μ X t) ∧
    ∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
      (_cs : CoxeterSystem M W),
      F16.IsIrreducible M →
        5 ≤ Fintype.card B →
          (∀ (i j : B), M.M i j ≤ 3) ∨
            ∃ (p : Fin (Fintype.card B) ≃ B),
              ∀ (i j : Fin (Fintype.card B)),
                M.M (p i) (p j) =
                  if i = j then 1 else if ↑i + 1 = ↑j ∨ ↑j + 1 = ↑i then if ↑i = 0 ∨ ↑j = 0 then 4 else 3 else 2
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp), [`P2T1.chiX`](VERIFY-DEFINITIONS-3.md#def-p2t1-chix), [`P2T1.IsMobius`](VERIFY-DEFINITIONS-3.md#def-p2t1-ismobius).

<a id="def-rem1-z12"></a>
**`REM1.z12`** (line 3776). The figure of the positive part in type `A₂`, `m = 1`: the sheet (as an index of `wd6`) and the second label of the edges `1, …, 12`.

```lean
def REM1.z12 : Fin 12 → Fin 6 :=
![0, 0, 2, 2, 1, 1, 4, 4, 3, 3, 5, 5]
```

<a id="def-rem1-x12"></a>
**`REM1.x12`** (line 3778). 

```lean
def REM1.x12 : Fin 12 → Bool :=
![true, false, true, false, true, false, true, false, true, false, true, false]
```

<a id="def-rem1-figpos"></a>
**`REM1.FIGPOS`** (line 3780). The twelve numbered edges of the positive part in the figure of the plane: the edge `k` joins the vertex of `θ` and the vertex of `α₂` or `α₁` in the sheet of `u = w (z12 k)`; the point of the label `v` in this sheet is `u y(v)`, `y(v) = -λ(t_K v)`.

```lean
def REM1.FIGPOS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  REM1.IsA2 χ a b →
    have w := REM1.wd6 cs a b;
    have y := fun (v : B →₀ ℝ) ↦ -P1APPA.lamb χ (P1APPA.tK χ v);
    have q := fun (u : W) (v : B →₀ ℝ) ↦ (v, ((F16.CoxeterSystem.geometricRepresentation cs) u) (y v));
    have E := fun (k : Fin 12) ↦
      {q (w (REM1.z12 k)) (F16.simpleRoot a + F16.simpleRoot b),
        q (w (REM1.z12 k)) (if REM1.x12 k = true then F16.simpleRoot b else F16.simpleRoot a)};
    (∀ v ∈ F16.positiveRoots cs,
        P1APPA.lamb χ v = ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) (y v)) ∧
      Function.Injective E ∧
        (∀ (s : Finset ((B →₀ ℝ) × (B →₀ ℝ))),
            (∃ (k : Fin 12), s = E k) ↔
              ∃ (C : Finset (B →₀ ℝ)) (u : W),
                P1APPA.IsClu χ C ∧ (∀ v ∈ C, v ∈ F16.positiveRoots cs) ∧ s = Finset.image (q u) C) ∧
          (Finset.univ.biUnion E).card = 9 ∧
            (∀ (k : Fin 12), cs.length (w (REM1.z12 k)) = ![0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3] k) ∧
              ∀ (k : Fin 12), (∀ v ∈ E k, ∃ j < k, v ∈ E j) ↔ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 11
```

Uses: [`REM1.IsA2`](VERIFY-DEFINITIONS-3.md#def-rem1-isa2), [`REM1.x12`](VERIFY-DEFINITIONS-3.md#def-rem1-x12), [`REM1.wd6`](VERIFY-DEFINITIONS-3.md#def-rem1-wd6), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REM1.z12`](VERIFY-DEFINITIONS-3.md#def-rem1-z12), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`P1APPA.tK`](VERIFY-DEFINITIONS-3.md#def-p1appa-tk).

<a id="def-rem1-eform"></a>
**`REM1.EFORM`** (line 3974). `λ' = -λ`, and the values of the form `E` on the images under `c_J` and on the simple roots of `J`.

```lean
def REM1.EFORM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B →₀ ℝ),
  TWU.lamV (P1T51B.swapC χ) b = -TWU.lamV χ b ∧
    (P1L42.E (P1T51B.swapC χ) (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) a)
            (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) b) =
          ((F16.CoxeterMatrix.geometricForm M) a)
            (TWU.lamV (P1T51B.swapC χ) (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) b)) ∧
        ((F16.CoxeterMatrix.geometricForm M) a)
            (TWU.lamV (P1T51B.swapC χ) (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) b)) =
          P1L42.E χ a b) ∧
      ∀ (j : B),
        χ.colour j = true →
          P1L42.E χ b (F16.simpleRoot j) =
              ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (F16.simpleRoot j) / 2 * b j ∧
            P1L42.E χ (F16.simpleRoot j) b =
              -(((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (F16.simpleRoot j) / 2 *
                  (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod true)) b) j)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`TWU.lamV`](VERIFY-DEFINITIONS.md#def-twu-lamv), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`P1L42.E`](VERIFY-DEFINITIONS-3.md#def-p1l42-e).

<a id="def-rem1-despol"></a>
**`REM1.DESPOL`** (line 3987). left and right descents give the same polynomial, and a conjugate system of simple reflections gives the same polynomial.

```lean
def REM1.DESPOL : Prop :=
∀ (B W : Type) [Fintype B] [inst : Group W] [inst_1 : Fintype W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
  ∑ v : W, Polynomial.X ^ {i : B | cs.length (v * cs.simple i) < cs.length v}.ncard =
      ∑ v : W, Polynomial.X ^ {i : B | cs.length (cs.simple i * v) < cs.length v}.ncard ∧
    ∀ (B' : Type) (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W) (e : B ≃ B') (u : W),
      (∀ (i : B), cs'.simple (e i) = u * cs.simple i * u⁻¹) →
        ∑ v : W, Polynomial.X ^ {i : B' | cs'.length (v * cs'.simple i) < cs'.length v}.ncard =
          ∑ v : W, Polynomial.X ^ {i : B | cs.length (v * cs.simple i) < cs.length v}.ncard
```

<a id="def-rem1-linkcm"></a>
**`REM1.LINKCM`** (line 3996). links of a Cohen–Macaulay complex are Cohen–Macaulay, as the link of `τ` in the link of `σ` is the link of `σ ∪ τ`; Cohen–Macaulay complexes are pure.

```lean
def REM1.LINKCM : Prop :=
(∀ (V : Type) [inst : LinearOrder V] (Δ : Finset (Finset V)),
    F1.IsCM Δ →
      (∀ s ∈ Δ, F1.IsCM (F1.link Δ s) ∧ ∀ t ∈ F1.link Δ s, F1.link (F1.link Δ s) t = F1.link Δ (s ∪ t)) ∧ F1.IsPure Δ) ∧
  ∀ (K : Type) [inst : Field K] (V : Type) [inst_1 : LinearOrder V] (Δ : Finset (Finset V)),
    P1C75F.IsCMK K Δ →
      (∀ s ∈ Δ, P1C75F.IsCMK K (F1.link Δ s) ∧ ∀ t ∈ F1.link Δ s, F1.link (F1.link Δ s) t = F1.link Δ (s ∪ t)) ∧
        F1.IsPure Δ
```

Uses: [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`P1C75F.IsCMK`](VERIFY-DEFINITIONS-3.md#def-p1c75f-iscmk), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-rem1-exporb"></a>
**`REM1.EXPORB`** (line 4004). `W` permutes the flats, and the exponents depend only on the orbit of the flat.

```lean
def REM1.EXPORB : Prop :=
∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Finite W] (cs : CoxeterSystem M W)
  (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
  P2T1.IsMobius cs μ →
    ∀ (b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ ↥X) → ℕ),
      P1T63.IsExp cs μ b →
        ∀ (X : Submodule ℝ (B →₀ ℝ)),
          P2T1.IsFlat cs X →
            ∀ (w : W),
              P2T1.IsFlat cs (Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) X) ∧
                Multiset.map (b (Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) w) X)) Finset.univ.val =
                  Multiset.map (b X) Finset.univ.val
```

Uses: [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`P1T63.IsExp`](VERIFY-DEFINITIONS-3.md#def-p1t63-isexp), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`P2T1.IsMobius`](VERIFY-DEFINITIONS-3.md#def-p2t1-ismobius).

<a id="def-rem1-clcount"></a>
**`REM1.CLCOUNT`** (line 4167). the number of the `m`-clusters `C` with the span `X_{D(C)}` in the orbit of `X`.

```lean
def REM1.CLCOUNT : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Fintype W]
  [DecidableEq W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
          P1OF.IsLabOrd cs χ m ρ →
            (∀ (C : Finset ((B →₀ ℝ) × ℕ)),
                P1OF.IsCl χ m C →
                  ∀ (X : Submodule ℝ (B →₀ ℝ)),
                    P1SEC2.XF χ (P1OF.Dset χ m ρ C) ∈ P1T63.orb cs X ↔
                      PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C) ∈ P1T63.orb cs X) ∧
              ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
                P2T1.IsMobius cs μ →
                  ∀ (b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ ↥X) → ℕ),
                    P1T63.IsExp cs μ b →
                      ∀ (X : Submodule ℝ (B →₀ ℝ)),
                        P2T1.IsFlat cs X →
                          ↑{C : Finset ((B →₀ ℝ) × ℕ) |
                                  P1OF.IsCl χ m C ∧ P1SEC2.XF χ (P1OF.Dset χ m ρ C) ∈ P1T63.orb cs X}.ncard =
                            (∏ i : Fin (Module.finrank ℝ ↥X), (↑m * ↑(P2L2.hC χ) + 1 - ↑(b X i))) /
                              (↑(P2T1.cardN cs X) / ↑(P2T1.cardWX cs X))
```

Uses: [`P2L2.hC`](VERIFY-DEFINITIONS-3.md#def-p2l2-hc), [`P2T1.cardWX`](VERIFY-DEFINITIONS-3.md#def-p2t1-cardwx), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1T63.orb`](VERIFY-DEFINITIONS-3.md#def-p1t63-orb), [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp), [`P1T63.IsExp`](VERIFY-DEFINITIONS-3.md#def-p1t63-isexp), [`P1SEC2.XF`](VERIFY-DEFINITIONS-3.md#def-p1sec2-xf), [`P1T63.piC`](VERIFY-DEFINITIONS-3.md#def-p1t63-pic), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P2T1.IsMobius`](VERIFY-DEFINITIONS-3.md#def-p2t1-ismobius), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`P2T1.cardN`](VERIFY-DEFINITIONS-3.md#def-p2t1-cardn).

<a id="def-rem1-indstep"></a>
**`REM1.IndStep`** (line 4245). The order that the vector `v` induces on the maximal cones `cone y(C)`, one step: `C` and `C'` are neighbours, and `v` and `cone y(C)` lie on one side of the hyperplane (orthogonal to `r`) of the common wall, `cone y(C')` on the other side.

```lean
def REM1.IndStep : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              F16.Bicolouring cs → ((B →₀ ℝ) → B →₀ ℝ) → (B →₀ ℝ) → Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (y : (B →₀ ℝ) → B →₀ ℝ) (v : B →₀ ℝ) (C C' : Finset (B →₀ ℝ)) ↦
  P1APPA.IsClu χ C ∧
    P1APPA.IsClu χ C' ∧
      C ≠ C' ∧
        ∃ a ∈ C,
          ∃ a' ∈ C',
            C.erase a = C'.erase a' ∧
              ∃ (r : B →₀ ℝ),
                (∀ b ∈ C.erase a, ((F16.CoxeterMatrix.geometricForm M) r) (y b) = 0) ∧
                  0 < ((F16.CoxeterMatrix.geometricForm M) r) v ∧
                    0 < ((F16.CoxeterMatrix.geometricForm M) r) (y a) ∧
                      ((F16.CoxeterMatrix.geometricForm M) r) (y a') < 0
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`P1APPA.IsClu`](VERIFY-DEFINITIONS-3.md#def-p1appa-isclu).

<a id="def-rem1-indord"></a>
**`REM1.INDORD`** (line 4253). 

```lean
def REM1.INDORD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (v : B →₀ ℝ),
  (∀ (i : B), 0 < ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) v) →
    ∀ (C C' : Finset (B →₀ ℝ)),
      (P1APPA.Before cs χ C C' →
          ∀ a ∈ C,
            ∀ a' ∈ C',
              C.erase a = C'.erase a' →
                0 < ((F16.CoxeterMatrix.geometricForm M) (P1APPA.g cs χ C a)) (-P1APPA.lamb χ a) ∧
                  ((F16.CoxeterMatrix.geometricForm M) (P1APPA.g cs χ C a)) (-P1APPA.lamb χ a') < 0 ∧
                    0 < ((F16.CoxeterMatrix.geometricForm M) (P1APPA.g cs χ C a)) v) ∧
        (P1APPA.Before cs χ C C' ↔ REM1.IndStep χ (fun (x : B →₀ ℝ) ↦ -P1APPA.lamb χ x) v C C') ∧
          (P1APPA.Before cs χ C C' ↔ REM1.IndStep χ (P1APPA.lamb χ) v C' C)
```

Uses: [`P1APPA.g`](VERIFY-DEFINITIONS-3.md#def-p1appa-g), [`P1APPA.Before`](VERIFY-DEFINITIONS-3.md#def-p1appa-before), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`P1APPA.lamb`](VERIFY-DEFINITIONS-3.md#def-p1appa-lamb), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`REM1.IndStep`](VERIFY-DEFINITIONS-3.md#def-rem1-indstep).

<a id="def-rem1-phi"></a>
**`REM1.PHI`** (line 4384). type `A₂`, `m = 1`, `J = {1}`: the first cluster `C = {-α₂, α₁}` has `D(C) = ∅` and `π(C) = γ`, of reflection length `2`.

```lean
def REM1.PHI : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  REM1.IsA2 χ a b →
    ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
      P1OF.IsLabOrd cs χ 1 ρ →
        have C := {(-F16.simpleRoot b, 1), (F16.simpleRoot a, 1)};
        (P1OF.IsFirst χ 1 ρ C ∅ ∧
            P1OF.Dset χ 1 ρ C = ∅ ∧ P1T63.piC cs χ 1 ρ C = P1L61.gam χ ∧ F9.reflLength cs (P1L61.gam χ) = 2) ∧
          (∀ (lt : Finset ((B →₀ ℝ) × ℕ) → Finset ((B →₀ ℝ) × ℕ) → Prop),
              (∀ (C₁ C₂ : Finset ((B →₀ ℝ) × ℕ)), lt C₁ C₂ → ¬lt C₂ C₁) →
                (∀ (C₁ C₂ : Finset ((B →₀ ℝ) × ℕ)),
                    P1OF.IsCl χ 1 C₁ →
                      P1OF.IsCl χ 1 C₂ →
                        {x : (B →₀ ℝ) × ℕ | x ∈ C₂ ∧ x.1 ∈ F16.positiveRoots cs}.ncard <
                            {x : (B →₀ ℝ) × ℕ | x ∈ C₁ ∧ x.1 ∈ F16.positiveRoots cs}.ncard →
                          lt C₁ C₂) →
                  ∀ (k : (B →₀ ℝ) × ℕ),
                    (k ∈ C ∧ ¬∃ (C' : Finset ((B →₀ ℝ) × ℕ)), P1OF.IsCl χ 1 C' ∧ lt C' C ∧ C.erase k ⊆ C') ↔
                      k = (F16.simpleRoot a, 1)) ∧
            F16.rootRefl cs (F16.simpleRoot a) = cs.simple a ∧ cs.simple a ≠ P1L61.gam χ ∧ cs.simple a ≠ (P1L61.gam χ)⁻¹
```

Uses: [`REM1.IsA2`](VERIFY-DEFINITIONS-3.md#def-rem1-isa2), [`F9.reflLength`](VERIFY-DEFINITIONS-2.md#def-f9-refllength), [`P1L61.gam`](VERIFY-DEFINITIONS-3.md#def-p1l61-gam), [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1T63.piC`](VERIFY-DEFINITIONS-3.md#def-p1t63-pic), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.IsFirst`](VERIFY-DEFINITIONS-3.md#def-p1of-isfirst), [`P1OF.Dset`](VERIFY-DEFINITIONS-3.md#def-p1of-dset), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots).

<a id="def-rem1-rlab"></a>
**`REM1.RLab`** (line 4398). The labels of a finite Coxeter group with the components `c`: the pairs of a component and a label of it.

```lean
@[reducible] def REM1.RLab : {B : Type} → CoxeterMatrix B → Type :=
fun {B : Type} (M : CoxeterMatrix B) ↦
  (c : (F16.coxeterGraph M).ConnectedComponent) × ({ b : B // P1RED14.pc M c b } →₀ ℝ) × ℕ
```

Uses: [`P1RED14.pc`](VERIFY-DEFINITIONS-3.md#def-p1red14-pc), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-rem1-rcomp"></a>
**`REM1.RComp`** (line 4402). compatible labels: compatible in the component if they are labels of one component, always compatible if not.

```lean
def REM1.RComp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → REM1.RLab M → REM1.RLab M → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (x y : REM1.RLab M) ↦
  ∀ (c : (F16.coxeterGraph M).ConnectedComponent) (p q : ({ b : B // P1RED14.pc M c b } →₀ ℝ) × ℕ),
    x = ⟨c, p⟩ → y = ⟨c, q⟩ → P1OF.CompatP (HXBRGAux.chiR cs ⋯ χ) m p q
```

Uses: [`HXBRGAux.restr`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-restr), [`REM1.RLab`](VERIFY-DEFINITIONS-3.md#def-rem1-rlab), [`HXBRGAux.chiR`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-chir), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1RED14.pc`](VERIFY-DEFINITIONS-3.md#def-p1red14-pc), [`P1OF.CompatP`](VERIFY-DEFINITIONS.md#def-p1of-compatp), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-rem1-rface"></a>
**`REM1.RFace`** (line 4407). A face: a set of pairwise compatible labels.

```lean
def REM1.RFace : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          [∀ (c : (F16.coxeterGraph M).ConnectedComponent), Finite (HXBRGAux.restr M (P1RED14.pc M c)).Group] →
            F16.Bicolouring cs → ℕ → Finset (REM1.RLab M) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [∀ (c : (F16.coxeterGraph M).ConnectedComponent), Finite (HXBRGAux.restr M (P1RED14.pc M c)).Group]
    (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (REM1.RLab M)) ↦
  (∀ x ∈ f, x.snd ∈ FUSS.labelsM (HXBRGAux.restr M (P1RED14.pc M x.fst)).toCoxeterSystem m) ∧
    ∀ x ∈ f, ∀ y ∈ f, x ≠ y → REM1.RComp cs χ m x y
```

Uses: [`HXBRGAux.restr`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-restr), [`REM1.RLab`](VERIFY-DEFINITIONS-3.md#def-rem1-rlab), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REM1.RComp`](VERIFY-DEFINITIONS-3.md#def-rem1-rcomp), [`P1RED14.pc`](VERIFY-DEFINITIONS-3.md#def-p1red14-pc), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-rem1-rjoin"></a>
**`REM1.RJOIN`** (line 4413). for a reducible finite Coxeter group the complex of the faces is the join of the complexes of the components: each set of labels is the disjoint union of its parts in the components in exactly one way, it is a face if and only if each part is a face, and the numbers of labels add.

```lean
def REM1.RJOIN : Prop :=
∀ (B W : Type) [inst : Fintype B] (M : CoxeterMatrix B) [inst_1 : Group W] [Finite W] (cs : CoxeterSystem M W)
  [inst_3 : ∀ (c : (F16.coxeterGraph M).ConnectedComponent), Finite (HXBRGAux.restr M (P1RED14.pc M c)).Group]
  (χ : F16.Bicolouring cs) (m : ℕ),
  (∀ (c : (F16.coxeterGraph M).ConnectedComponent), F16.IsIrreducible (HXBRGAux.restr M (P1RED14.pc M c))) ∧
    (∀ (f : Finset (REM1.RLab M)),
        ∃! g : (c : (F16.coxeterGraph M).ConnectedComponent) → Finset (({ b : B // P1RED14.pc M c b } →₀ ℝ) × ℕ),
          f = Finset.univ.sigma g) ∧
      ∀ (g : (c : (F16.coxeterGraph M).ConnectedComponent) → Finset (({ b : B // P1RED14.pc M c b } →₀ ℝ) × ℕ)),
        (REM1.RFace cs χ m (Finset.univ.sigma g) ↔
            ∀ (c : (F16.coxeterGraph M).ConnectedComponent), g c ∈ P1OF.gammaP (HXBRGAux.chiR cs ⋯ χ) m) ∧
          (Finset.univ.sigma g).card = ∑ c : (F16.coxeterGraph M).ConnectedComponent, (g c).card
```

Uses: [`HXBRGAux.restr`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-restr), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`REM1.RLab`](VERIFY-DEFINITIONS-3.md#def-rem1-rlab), [`HXBRGAux.chiR`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-chir), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REM1.RFace`](VERIFY-DEFINITIONS-3.md#def-rem1-rface), [`P1RED14.pc`](VERIFY-DEFINITIONS-3.md#def-p1red14-pc), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-rem1-nums"></a>
**`REM1.Nums`** (line 4559). The complex `K` has the empty face, `v` vertices and `e` faces of two vertices, and no other face.

```lean
def REM1.Nums : {V : Type} → Finset (Finset V) → ℕ → ℕ → Prop :=
fun {V : Type} (K : Finset (Finset V)) (v e : ℕ) ↦
  (∀ s ∈ K, s.card ≤ 2) ∧
    {s : Finset V | s ∈ K ∧ s.card = 0}.ncard = 1 ∧
      {s : Finset V | s ∈ K ∧ s.card = 1}.ncard = v ∧ {s : Finset V | s ∈ K ∧ s.card = 2}.ncard = e
```

<a id="def-rem1-fnum"></a>
**`REM1.FNUM`** (line 4563). the numbers of the faces of the complexes of type `A₂`: `1, 24, 72` and `1, 18, 42` (positive part) at `m = 2`, `1, 15, 30` and `1, 9, 12` (positive part) at `m = 1`.

```lean
def REM1.FNUM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
  Fintype.card B = 2 →
    (∀ (i j : B), i ≠ j → M.M i j = 3) →
      REM1.Nums (P1OF.cpfL cs χ 2) 24 72 ∧
        REM1.Nums (P1T51B.cpfPos cs χ 2) 18 42 ∧
          REM1.Nums (P1OF.cpfL cs χ 1) 15 30 ∧ REM1.Nums (P1T51B.cpfPos cs χ 1) 9 12
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`REM1.Nums`](VERIFY-DEFINITIONS-3.md#def-rem1-nums), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`P1T51B.cpfPos`](VERIFY-DEFINITIONS-3.md#def-p1t51b-cpfpos).

<a id="def-rem1-wprod"></a>
**`REM1.WPROD`** (line 4658). for a product `W = W_1 × ⋯ × W_r` with components `cs i`, acting on the product of the spaces component by component, let `f = f_1 ∪ ⋯ ∪ f_r` be a face and `p i` the product of the reflections of `f_i` in an order that the printed definition asks for.

```lean
def REM1.WPROD : Prop :=
∀ (r : ℕ) (B W : Fin r → Type) [inst : (i : Fin r) → Fintype (B i)] [(i : Fin r) → DecidableEq (B i)]
  (M : (i : Fin r) → CoxeterMatrix (B i)) [inst_2 : (i : Fin r) → Group (W i)] [inst_3 : ∀ (i : Fin r), Finite (W i)]
  (cs : (i : Fin r) → CoxeterSystem (M i) (W i)),
  (∀ (i : Fin r), F16.IsIrreducible (M i)) →
    ∀ (χ : (i : Fin r) → F16.Bicolouring (cs i)) (m : ℕ),
      1 ≤ m →
        ∀ (f : (i : Fin r) → Finset ((B i →₀ ℝ) × ℕ)),
          (∀ (i : Fin r), f i ∈ P1OF.gammaP (χ i) m) →
            ∀ (p : (i : Fin r) → W i),
              (∀ (i : Fin r), P1SEC2.IsDJVProduct (cs i) (χ i) (f i) (p i)) →
                ∀ (g : (i : Fin r) → W i),
                  (∀ (v : (i : Fin r) → B i →₀ ℝ),
                      (∀ (i : Fin r),
                          ((F16.CoxeterSystem.geometricRepresentation (cs i))
                                ((χ i).prod false * p i * (χ i).prod true))
                              (v i) =
                            v i) →
                        ∀ (i : Fin r), ((F16.CoxeterSystem.geometricRepresentation (cs i)) (g i)) (v i) = v i) ↔
                    ∀ (i : Fin r), g i ∈ P1C53B.WF (cs i) (χ i) (f i)
```

Uses: [`P1SEC2.IsDJVProduct`](VERIFY-DEFINITIONS-3.md#def-p1sec2-isdjvproduct), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C53B.WF`](VERIFY-DEFINITIONS-3.md#def-p1c53b-wf), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

<a id="def-rem1-exch"></a>
**`REM1.EXCH`** (line 4704). of two clusters that differ in one label the one with the smaller label comes first.

```lean
def REM1.EXCH : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ),
  P1OF.IsLabOrd cs χ m ρ →
    ∀ (C C' : Finset ((B →₀ ℝ) × ℕ)),
      P1OF.IsCl χ m C →
        P1OF.IsCl χ m C' → ∀ k ∈ C, ∀ l ∈ C', k ≠ l → C.erase k = C'.erase l → (P1OF.lexLt ρ C' C ↔ ρ l < ρ k)
```

Uses: [`P1OF.IsCl`](VERIFY-DEFINITIONS-3.md#def-p1of-iscl), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1OF.lexLt`](VERIFY-DEFINITIONS-3.md#def-p1of-lexlt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rem1-wfxf"></a>
**`REM1.WFXF`** (line 4710). `W_f = W_{X_f}`, the pointwise stabiliser of the span `X_f` of the `λ(a)`, `a ∈ f`.

```lean
def REM1.WFXF : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∀ f ∈ P1OF.gammaP χ m,
          ∀ (g : W),
            g ∈ P1C53B.WF cs χ f ↔ ∀ x ∈ P1SEC2.XF χ f, ((F16.CoxeterSystem.geometricRepresentation cs) g) x = x
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1C53B.WF`](VERIFY-DEFINITIONS-3.md#def-p1c53b-wf), [`P1SEC2.XF`](VERIFY-DEFINITIONS-3.md#def-p1sec2-xf), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.gammaP`](VERIFY-DEFINITIONS.md#def-p1of-gammap).

<a id="def-rem1-negim"></a>
**`REM1.NEGIM`** (line 4716). the half-step is a bijection of the labels; the labels of the positions `m h` and `m h + 1` of the colouring `(K, J)` are the images of the negative labels.

```lean
def REM1.NEGIM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        Set.BijOn (P1T51B.H χ m) ↑(FUSS.labelsM cs m) ↑(FUSS.labelsM cs m) ∧
          ∀ b ∈ FUSS.labelsM cs m,
            P1OF.pos (P1T51B.swapC χ) m b = m * χ.order ∨ P1OF.pos (P1T51B.swapC χ) m b = m * χ.order + 1 ↔
              ∃ a ∈ FUSS.labelsM cs m, a.1 ∉ F16.positiveRoots cs ∧ P1T51B.H χ m a = b
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1T51B.H`](VERIFY-DEFINITIONS-3.md#def-p1t51b-h), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`F16.positiveRoots`](VERIFY-DEFINITIONS.md#def-f16-positiveroots), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem1-theta"></a>
**`REM1.THETA`** (line 4725). the restriction face of the facet `[{θ, α₂}, w]` of the positive part in type `A₂`, `m = 1`, contains the vertex of `α₂`, and it contains the vertex of `θ` if and only if `w c_K θ = w α₁ < 0`.

```lean
def REM1.THETA : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
  REM1.IsA2 χ a b →
    ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ),
      P1OF.IsLabOrd cs (P1T51B.swapC χ) 1 ρ →
        have C := {(F16.simpleRoot a + F16.simpleRoot b, 1), (F16.simpleRoot b, 1)};
        ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (F16.simpleRoot a + F16.simpleRoot b) =
            F16.simpleRoot a ∧
          ∀ (w : W),
            (F16.simpleRoot b, 1) ∈ P1T51BT.Tplus cs χ 1 ρ C w ∧
              ((F16.simpleRoot a + F16.simpleRoot b, 1) ∈ P1T51BT.Tplus cs χ 1 ρ C w ↔
                P1OF.IsNegRoot cs (((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot a)))
```

Uses: [`REM1.IsA2`](VERIFY-DEFINITIONS-3.md#def-rem1-isa2), [`P1T51B.swapC`](VERIFY-DEFINITIONS-3.md#def-p1t51b-swapc), [`P1OF.IsLabOrd`](VERIFY-DEFINITIONS-3.md#def-p1of-islabord), [`P1OF.IsNegRoot`](VERIFY-DEFINITIONS-3.md#def-p1of-isnegroot), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1T51BT.Tplus`](VERIFY-DEFINITIONS-3.md#def-p1t51bt-tplus), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rem1-roots"></a>
**`REM1.ROOTS`** (line 4736). a monic integer polynomial of degree `d` whose sign for `t < 0` is `(-1)^d` and that has `d - 1` different integer roots is a product of `d` factors `t - b_i` with natural numbers `b_i`; and `χ(A^X, t)` is monic of degree `d = dim X` with this sign, so the theorem holds for `X` if `χ(A^X, t)` has `d - 1` different integer roots.

```lean
def REM1.ROOTS : Prop :=
(∀ (p : Polynomial ℤ) (d : ℕ),
    p.Monic →
      p.natDegree = d →
        (∀ t < 0, 0 < (-1) ^ d * Polynomial.eval t p) →
          ∀ (S : Finset ℤ),
            d ≤ S.card + 1 →
              (∀ s ∈ S, Polynomial.eval s p = 0) →
                ∃ (b : Fin d → ℕ), p = ∏ i : Fin d, (Polynomial.X - Polynomial.C ↑(b i))) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
        P2T1.IsMobius cs μ →
          ∀ (X : Submodule ℝ (B →₀ ℝ)),
            P2T1.IsFlat cs X →
              (∃ (p : Polynomial ℤ),
                  (∀ (t : ℤ), Polynomial.eval t p = P2T1.chiX cs μ X t) ∧
                    p.Monic ∧
                      p.natDegree = Module.finrank ℝ ↥X ∧
                        ∀ t < 0, 0 < (-1) ^ Module.finrank ℝ ↥X * Polynomial.eval t p) ∧
                ∀ (S : Finset ℤ),
                  Module.finrank ℝ ↥X ≤ S.card + 1 →
                    (∀ s ∈ S, P2T1.chiX cs μ X s = 0) →
                      ∃ (b : Fin (Module.finrank ℝ ↥X) → ℕ),
                        ∀ (t : ℤ), P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ ↥X), (t - ↑(b i))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`P2T1.chiX`](VERIFY-DEFINITIONS-3.md#def-p2t1-chix), [`P2T1.IsMobius`](VERIFY-DEFINITIONS-3.md#def-p2t1-ismobius).

<a id="def-rem1-xzero"></a>
**`REM1.XZERO`** (line 4750). the flat `X₀` of `S₄`: the Coxeter number `h`, the order of `γ`, is `4`; `X₀` has dimension 1; and a flat of dimension 1 has the weight `∏ (m h + 1 - b_i) = m h` in the sum over the flats, so `X₀` has the weight `4 m`.

```lean
def REM1.XZERO : Prop :=
(∀ (γ : Equiv.Perm (Fin 4)),
    γ = Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) ∨ γ = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 →
      orderOf γ = 4) ∧
  (∃ (L : Submodule ℝ (Fin 4 → ℝ)),
      ↑L = {x : Fin 4 → ℝ | ∑ i : Fin 4, x i = 0 ∧ x 0 = x 3 ∧ x 1 = x 2} ∧ Module.finrank ℝ ↥L = 1) ∧
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst : Group W] [Fintype W] [DecidableEq W]
      (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
      P2T1.IsMobius cs μ →
        ∀ (b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ ↥X) → ℕ),
          P1T63.IsExp cs μ b →
            ∀ (X : Submodule ℝ (B →₀ ℝ)),
              P2T1.IsFlat cs X →
                Module.finrank ℝ ↥X = 1 →
                  ∀ (m h : ℕ), ∏ i : Fin (Module.finrank ℝ ↥X), (↑m * ↑h + 1 - ↑(b X i)) = ↑m * ↑h
```

Uses: [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat), [`P1T63.IsExp`](VERIFY-DEFINITIONS-3.md#def-p1t63-isexp), [`P2T1.IsMobius`](VERIFY-DEFINITIONS-3.md#def-p2t1-ismobius).

## File `Library/Steps/Rem3.lean`

<a id="def-rem3-mb2"></a>
**`REM3.mB2`** (line 6377). The Coxeter matrix of `B₂`, `A₃`, `B₃`, `D₄` (branch node `1`), nodes from `0`.

```lean
def REM3.mB2 : Fin 2 → Fin 2 → ℕ :=
![![1, 4], ![4, 1]]
```

<a id="def-rem3-ma3"></a>
**`REM3.mA3`** (line 6379). 

```lean
def REM3.mA3 : Fin 3 → Fin 3 → ℕ :=
![![1, 3, 2], ![3, 1, 3], ![2, 3, 1]]
```

<a id="def-rem3-mb3"></a>
**`REM3.mB3`** (line 6380). 

```lean
def REM3.mB3 : Fin 3 → Fin 3 → ℕ :=
![![1, 3, 2], ![3, 1, 4], ![2, 4, 1]]
```

<a id="def-rem3-md4"></a>
**`REM3.mD4`** (line 6381). 

```lean
def REM3.mD4 : Fin 4 → Fin 4 → ℕ :=
![![1, 3, 2, 2], ![3, 1, 3, 3], ![2, 3, 1, 2], ![2, 3, 2, 1]]
```

## File `Library/Steps/Rem8.lean`

<a id="def-rem8-sh"></a>
**`REM8.sh`** (line 51). the shift `sh(t, i) = (t + h + 2, i*)` of the places, and its inverse.

```lean
def REM8.sh : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) ↦
  (x.1 + ↑χ.order + 2, st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-samelabel"></a>
**`REM8.SameLabel`** (line 55). `x'` is a lift of the label of `x`: it is `sh^m x` for an integer `m` (`n` steps up from one of the two to the other).

```lean
def REM8.SameLabel : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x x' : ℤ × B) ↦
  ∃ (n : ℕ), (REM8.sh χ st)^[n] x = x' ∨ (REM8.sh χ st)^[n] x' = x
```

Uses: [`REM8.sh`](VERIFY-DEFINITIONS-3.md#def-rem8-sh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rem8-labels"></a>
**`REM8.LABELS`** (line 59). Section 1 and the text after Definition 2.3.

```lean
def REM8.LABELS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (F16.longest cs Set.univ)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            Set.BijOn (REM8.sh χ st) {x : ℤ × B | FANPLACE.Pl χ x} {x : ℤ × B | FANPLACE.Pl χ x} ∧
              (∀ (x : ℤ × B),
                  FANPLACE.Pl χ x →
                    ∀ (s : ℤ),
                      ∃! x' : ℤ × B, FANPLACE.Pl χ x' ∧ REM8.SameLabel χ st x x' ∧ s ≤ x'.1 ∧ x'.1 ≤ s + ↑χ.order + 1) ∧
                ∀ (x y : ℤ × B),
                  FANPLACE.Pl χ x →
                    FANPLACE.Pl χ y →
                      FANPLACE.ip M (FANPLACE.dd χ (REM8.sh χ st y)) (FANPLACE.ll χ ω (REM8.sh χ st x)) =
                          FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) ∧
                        FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (REM8.sh χ st y)) =
                            -FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (y.1 + 2, y.2)) ∧
                          -FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (y.1 + 2, y.2)) =
                              FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) ∧
                            (x.1 = y.1 →
                                x ≠ y →
                                  FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0 ∧
                                    FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) = 0) ∧
                              (x.1 - y.1 = 1 ∨ x.1 - y.1 = ↑χ.order + 1 →
                                  FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) ∧
                                (x ≠ y →
                                  0 ≤ x.1 - y.1 →
                                    x.1 - y.1 ≤ ↑χ.order + 1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) ≤ 0)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`REM8.sh`](VERIFY-DEFINITIONS-3.md#def-rem8-sh), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`REM8.SameLabel`](VERIFY-DEFINITIONS-3.md#def-rem8-samelabel), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-linkfan"></a>
**`REM8.LINKFAN`** (line 407). Section 6.1. Let `Φ` be a complete simplicial fan in a space `U` of dimension `d`, and let `A` be a face with `m` vertices.

```lean
def REM8.LINKFAN : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [FiniteDimensional ℝ U] [inst_3 : LinearOrder ι]
  (ρ : ι → U) (Φ : Finset (Finset ι)),
  F74.IsCompleteFan ⊤ ρ Φ →
    ∀ A ∈ Φ,
      Module.finrank ℝ (U ⧸ Submodule.span ℝ (ρ '' ↑A)) + A.card = Module.finrank ℝ U ∧
        F74.IsCompleteFan ⊤ (fun (a : ι) ↦ (Submodule.span ℝ (ρ '' ↑A)).mkQ (ρ a)) (F1.link Φ A)
```

Uses: [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-rem8-bracket"></a>
**`REM8.BRACKET`** (line 598). Section 4.4. `[k]_m = (z^k - z^(-k))/(z - z^(-1))` for `m = z + z^(-1)` is a polynomial in `m`: it is `S_{k-1}(m)` with the rescaled Chebyshev polynomials of the second kind; and `[k]_{2 cos θ} = sin(kθ)/sin θ`.

```lean
def REM8.BRACKET : Prop :=
(∀ (K : Type) [inst : Field K] (z : K),
    z ≠ 0 →
      z ^ 2 ≠ 1 →
        ∀ (k : ℤ), (z ^ k - z ^ (-k)) / (z - z⁻¹) = Polynomial.eval (z + z⁻¹) (Polynomial.Chebyshev.S K (k - 1))) ∧
  ∀ (θ : ℝ),
    Real.sin θ ≠ 0 →
      ∀ (k : ℤ), Polynomial.eval (2 * Real.cos θ) (Polynomial.Chebyshev.S ℝ (k - 1)) = Real.sin (↑k * θ) / Real.sin θ
```

<a id="def-rem8-tstar"></a>
**`REM8.TSTAR`** (line 615). Section 11, the times at which a vector is real.

```lean
def REM8.TSTAR : Prop :=
∀ (m h : ℕ),
  1 ≤ m →
    2 ≤ h →
      ∀ (L k₀ ts : ℕ),
        L = m * h + 2 →
          k₀ = (m + 1) / 2 →
            ts = k₀ * h + 1 →
              (h + 1 ≤ ts ∧ ts ≤ L - 1) ∧
                (Even m → m * ts = k₀ * L) ∧
                  (Odd m → m * ts + 1 = k₀ * L) ∧
                    ∀ t ≤ L - 1, (L ∣ m * t ↔ t = 0 ∨ Even m ∧ t = ts) ∧ (L ∣ m * t + 1 ↔ Odd m ∧ t = ts)
```

<a id="def-rem8-twoweights"></a>
**`REM8.TWOWEIGHTS`** (line 633). Section 11, the two weights.

```lean
def REM8.TWOWEIGHTS : Prop :=
∀ (q : ℝ) (h : ℕ),
  0 < q →
    2 ≤ h →
      0 < Real.sin ((↑h + 1) * (Real.pi / (↑h + 1))) + q * Real.sin (↑h * (Real.pi / (↑h + 1))) ∧
        Real.sin ((↑h + 1) * (Real.pi / ↑h)) + q * Real.sin (↑h * (Real.pi / ↑h)) < 0 ∧
          (∃ (η : ℝ), Real.pi / (↑h + 1) < η ∧ η < Real.pi / ↑h ∧ Real.sin ((↑h + 1) * η) + q * Real.sin (↑h * η) = 0) ∧
            ∀ (η : ℝ),
              Real.pi / (↑h + 1) < η →
                η < Real.pi / ↑h →
                  Real.sin ((↑h + 1) * η) + q * Real.sin (↑h * η) = 0 →
                    ∀ (φ₁ φ₂ : ℝ → ℝ),
                      (∀ (j : ℝ), φ₁ j = Real.sin (j * η)) →
                        (∀ (j : ℝ), φ₂ j = Real.sin (j * η) + q * Real.sin ((j - 1) * η)) →
                          φ₁ 0 = 0 ∧
                            φ₂ (↑h + 1) = 0 ∧
                              (∀ (j : ℝ), φ₁ (j - 1) + φ₁ (j + 1) = 2 * Real.cos η * φ₁ j) ∧
                                (∀ (j : ℝ), φ₂ (j - 1) + φ₂ (j + 1) = 2 * Real.cos η * φ₂ j) ∧
                                  0 < Real.sin η / Real.sin (↑h * η) ∧
                                    (∀ (j : ℝ), φ₂ j = Real.sin η / Real.sin (↑h * η) * Real.sin ((↑h + 1 - j) * η)) ∧
                                      (∀ (j : ℝ), 1 ≤ j → j ≤ ↑h → 0 < φ₁ j ∧ 0 < φ₂ j) ∧
                                        (∀ (j : ℝ), φ₁ j + q * φ₁ (j - 1) = φ₂ j) ∧
                                          ∀ (j : ℝ), φ₂ j + q * φ₂ (j + 1) = (1 + q ^ 2 + 2 * q * Real.cos η) * φ₁ j
```

<a id="def-rem8-prt"></a>
**`REM8.prt`** (line 871). the span of the parts `A t` of a grading with `t ∈ S`.

```lean
def REM8.prt : {H : Type} →
  [inst : AddCommGroup H] → [inst_1 : _root_.Module ℝ H] → (ℤ → Submodule ℝ H) → Set ℤ → Submodule ℝ H :=
fun {H : Type} [AddCommGroup H] [_root_.Module ℝ H] (A : ℤ → Submodule ℝ H) (S : Set ℤ) ↦ ⨆ t ∈ S, A t
```

<a id="def-rem8-cuts"></a>
**`REM8.cutS`** (line 874). the cut space `V_s = A_{<s} ∩ B_{≥s}`.

```lean
def REM8.cutS : {H : Type} →
  [inst : AddCommGroup H] →
    [inst_1 : _root_.Module ℝ H] → (ℤ → Submodule ℝ H) → (ℤ → Submodule ℝ H) → ℤ → Submodule ℝ H :=
fun {H : Type} [AddCommGroup H] [_root_.Module ℝ H] (A B : ℤ → Submodule ℝ H) (s : ℤ) ↦
  REM8.prt A (Set.Iio s) ⊓ REM8.prt B (Set.Ici s)
```

Uses: [`REM8.prt`](VERIFY-DEFINITIONS-3.md#def-rem8-prt).

<a id="def-rem8-cutspaces"></a>
**`REM8.CUTSPACES`** (line 877). Section 4.2, and Section 11.3 for `sh_m` in the place of `sh`.

```lean
def REM8.CUTSPACES : Prop :=
∀ (H V : Type) [inst : AddCommGroup H] [inst_1 : _root_.Module ℝ H] [inst_2 : AddCommGroup V]
  [inst_3 : _root_.Module ℝ V] (A B : ℤ → Submodule ℝ H) (h : ℕ),
  DirectSum.IsInternal A →
    DirectSum.IsInternal B →
      (∀ (T : ℤ), B T ≤ REM8.prt A (Set.Icc (T - ↑h) T)) →
        (∀ (t : ℤ), A t ≤ REM8.prt B (Set.Icc t (t + ↑h))) →
          ∃ (α : ℤ → H →ₗ[ℝ] H) (β : ℤ → H →ₗ[ℝ] H) (P : ℤ → H →ₗ[ℝ] H),
            (∀ (s : ℤ),
                (∀ z ∈ REM8.prt A (Set.Iio s), (α s) z = z) ∧
                  (∀ z ∈ REM8.prt A (Set.Ici s), (α s) z = 0) ∧
                    (∀ z ∈ REM8.prt B (Set.Ici s), (β s) z = z) ∧ ∀ z ∈ REM8.prt B (Set.Iio s), (β s) z = 0) ∧
              (∀ (s : ℤ),
                  REM8.prt B (Set.Iio s) ≤ REM8.prt A (Set.Iio s) ∧
                    REM8.prt A (Set.Ici s) ≤ REM8.prt B (Set.Ici s) ∧
                      REM8.prt B (Set.Iio s) ⊔ REM8.cutS A B s = REM8.prt A (Set.Iio s) ∧
                        Disjoint (REM8.prt B (Set.Iio s)) (REM8.cutS A B s) ∧
                          IsCompl (REM8.cutS A B s) (REM8.prt B (Set.Iio s) ⊔ REM8.prt A (Set.Ici s)) ∧
                            REM8.cutS A B s ≤ REM8.prt A (Set.Icc (s - ↑h) (s - 1)) ∧
                              (∀ (z : H),
                                  (P s) z ∈ REM8.cutS A B s ∧
                                    z - (P s) z ∈ REM8.prt B (Set.Iio s) ⊔ REM8.prt A (Set.Ici s)) ∧
                                P s = α s ∘ₗ β s ∧
                                  P s = β s ∘ₗ α s ∧
                                    ∀ w ∈ REM8.cutS A B s,
                                      w - (P (s + 1)) w ∈ B s ∧
                                        w - (P (s - 1)) w ∈ A (s - 1) ∧
                                          ∀ (k : ℕ),
                                            Nat.rec w (fun (i : ℕ) (u : H) ↦ (P (s + ↑i + 1)) u) k = (β (s + ↑k)) w ∧
                                              Nat.rec w (fun (i : ℕ) (u : H) ↦ (P (s - ↑i - 1)) u) k = (α (s - ↑k)) w) ∧
                (∀ (L : ℤ) (σ : H ≃ₗ[ℝ] H),
                    (∀ (t : ℤ), Submodule.map (↑σ) (A t) = A (t + L)) →
                      (∀ (t : ℤ), Submodule.map (↑σ) (B t) = B (t + L)) →
                        ∀ (s : ℤ),
                          Submodule.map (↑σ) (REM8.cutS A B s) = REM8.cutS A B (s + L) ∧
                            ∀ (z : H), (P (s + L)) (σ z) = σ ((P s) z)) ∧
                  ∀ (ϱ : H →ₗ[ℝ] V) (s : ℤ),
                    Set.InjOn ⇑ϱ ↑(REM8.prt A (Set.Icc (s - ↑h) (s - 1))) → Set.InjOn ⇑ϱ ↑(REM8.cutS A B s)
```

Uses: [`REM8.cutS`](VERIFY-DEFINITIONS-3.md#def-rem8-cuts), [`REM8.prt`](VERIFY-DEFINITIONS-3.md#def-rem8-prt).

<a id="def-rem8-rsgrp"></a>
**`REM8.RSgrp`** (line 1081). `⟨R, S₁⟩`, as the composites of the two maps of the vertices.

```lean
def REM8.RSgrp : (Q : F18.CoxFactor) → Submonoid (Function.End (F16.CPFVtx Q.B)) :=
fun (Q : F18.CoxFactor) ↦ Submonoid.closure {F16.Rx Q.chi, F16.Sx Q.chi}
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx).

<a id="def-rem8-permrem"></a>
**`REM8.PERMREM`** (line 1084). Remark after Theorem 7.3.

```lean
def REM8.PERMREM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (D : L85Cyc.Blocks cs χ) (p : (a : D.A) → Equiv.Perm (D.J a))
  (F : (a : D.A) → D.J a → Function.End (F16.CPFVtx (D.Q a).B)) (w : (a : D.A) → D.J a → (D.Q a).G)
  (T : F16.CPFVtx B → F16.CPFVtx B),
  (∀ (a : D.A) (k : D.J a), F a k ∈ REM8.RSgrp (D.Q a)) →
    (∀ (a : D.A) (k : D.J a),
        ∀ v ∈ F16.verts (F16.cpf (D.Q a).cs (D.Q a).chi),
          T (D.emb a k v) = D.emb a ((p a) k) (F a ((p a) k) (F16.act (D.Q a).cs (w a ((p a) k)) v))) →
      (∀ (a : D.A) (k : D.J a),
          ∃ G ∈ REM8.RSgrp (D.Q a),
            ∃ (u : (D.Q a).G),
              ∀ v ∈ F16.verts (F16.cpf (D.Q a).cs (D.Q a).chi),
                T^[Function.minimalPeriod (⇑(p a)) k] (D.emb a k v) = D.emb a k (G (F16.act (D.Q a).cs u v))) ∧
        (Set.BijOn T ↑(F16.verts (F16.cpf cs χ)) ↑(F16.verts (F16.cpf cs χ)) →
          (∀ s ⊆ F16.verts (F16.cpf cs χ), s ∈ F16.cpf cs χ ↔ Finset.image T s ∈ F16.cpf cs χ) →
            F1.IsPure (F16.orbitC (F16.cpf cs χ) T) ∧ F1.IsCM (F16.orbitC (F16.cpf cs χ) T))
```

Uses: [`REM8.RSgrp`](VERIFY-DEFINITIONS-3.md#def-rem8-rsgrp), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`L85Cyc.Blocks.emb`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks-emb), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder).

<a id="def-rem8-height"></a>
**`REM8.HEIGHT`** (line 1107). Section 9.3. A height function determines the Coxeter element: if two orders `l`, `l'` of the simple reflections have a common height function, then their products are equal.

```lean
def REM8.HEIGHT : Prop :=
∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [inst : Group W] (cs : CoxeterSystem M W) (l l' : List B),
  (∀ (i : B), i ∈ l) →
    l.Nodup →
      (∀ (i : B), i ∈ l') →
        l'.Nodup →
          ∀ (ξ : B → ℤ),
            FTACY.HeightOf M l ξ → FTACY.HeightOf M l' ξ → (List.map cs.simple l).prod = (List.map cs.simple l').prod
```

Uses: [`FTACY.HeightOf`](VERIFY-DEFINITIONS-2.md#def-ftacy-heightof).

<a id="def-rem8-flatfix"></a>
**`REM8.FLATFIX`** (line 1123). Section 6.2. `Y` is a flat: the set of the common fixed points of a set `D` of reflections.

```lean
def REM8.FLATFIX : Prop :=
∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [inst : Group W] [Finite W] (cs : CoxeterSystem M W) (D : Set W),
  (∀ t ∈ D, ∃ (r : B →₀ ℝ), F9.IsPosRootOf cs t r) →
    ∀ (Y : Set (B →₀ ℝ)),
      Y = {x : B →₀ ℝ | ∀ t ∈ D, ((F16.CoxeterSystem.geometricRepresentation cs) t) x = x} →
        ∃ (WY : Subgroup W),
          (∀ (g : W), g ∈ WY ↔ ∀ y ∈ Y, ((F16.CoxeterSystem.geometricRepresentation cs) g) y = y) ∧
            WY = Subgroup.closure {t : W | t ∈ WY ∧ ∃ (r : B →₀ ℝ), F9.IsPosRootOf cs t r} ∧
              Y = {x : B →₀ ℝ | ∀ g ∈ WY, ((F16.CoxeterSystem.geometricRepresentation cs) g) x = x}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F9.IsPosRootOf`](VERIFY-DEFINITIONS-2.md#def-f9-isposrootof).

<a id="def-rem8-numf"></a>
**`REM8.NUMF`** (line 1140). Section 5.1. The complex `CPF(W)` has `|W| Cat(W)` facets, where `Cat(W)` is the number of clusters.

```lean
def REM8.NUMF : Prop :=
∀ (Q : F18.CoxFactor), (F1.facets (F16.cpf Q.cs Q.chi)).card = Nat.card Q.G * FANCOUNT.Cat Q.chi
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`FANCOUNT.Cat`](VERIFY-DEFINITIONS.md#def-fancount-cat), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets).

<a id="def-rem8-isdih"></a>
**`REM8.IsDih`** (line 1424). `R` and `S₁` generate a dihedral group of order `2N`, `N ≥ 3`, with `S₂ = R⁻¹ S₁`: `R` has the order `N`, `S₁` is an involution and not a power of `R`; the elements that are not powers of `R` are the reflections `R^k S₁`; `R^l S₁ R^(-l) = R^(2l) S₁` and `R^l S₂ R^(-l) = R^(2l-1) S₁`; each reflection is conjugate to `S₁` or to `S₂`; and `S₁`, `S₂` are conjugate to each other exactly when `N` is odd.

```lean
def REM8.IsDih.{u_1} : {G : Type u_1} → [Group G] → ℕ → G → G → G → Prop :=
fun {G : Type u_1} [Group G] (N : ℕ) (R S₁ S₂ : G) ↦
  orderOf R = N ∧
    S₁ * S₁ = 1 ∧
      S₂ = R⁻¹ * S₁ ∧
        S₁ ∉ Subgroup.zpowers R ∧
          Nonempty (DihedralGroup N ≃* ↥(Subgroup.closure {R, S₁})) ∧
            Nat.card ↥(Subgroup.closure {R, S₁}) = 2 * N ∧
              (∀ g ∈ Subgroup.closure {R, S₁}, g ∉ Subgroup.zpowers R → ∃ (k : ℤ), g = R ^ k * S₁) ∧
                (∀ (l : ℤ), R ^ l * S₁ * R ^ (-l) = R ^ (2 * l) * S₁ ∧ R ^ l * S₂ * R ^ (-l) = R ^ (2 * l - 1) * S₁) ∧
                  (∀ (k : ℤ),
                      ∃ g ∈ Subgroup.closure {R, S₁}, g * (R ^ k * S₁) * g⁻¹ = S₁ ∨ g * (R ^ k * S₁) * g⁻¹ = S₂) ∧
                    ((∃ g ∈ Subgroup.closure {R, S₁}, g * S₁ * g⁻¹ = S₂) ↔ Odd N)
```

<a id="def-rem8-gauge"></a>
**`REM8.GAUGE`** (line 1794). Section 8, text before Proposition 8.4.

```lean
def REM8.GAUGE : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
          F74.IsDecoration cs χ k →
            (∀ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))),
                FANPOLY.IsFaceFanOf cs χ ω k P →
                  FANPOLY.LinearOnCones cs χ ω k (gauge P) ∧ FANPOLY.StrictlyConvex cs χ ω k (gauge P)) ∧
              ∀ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)),
                FANPOLY.IsNormalFanOf cs χ ω k P →
                  (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                      ∃ p ∈ P, sSup ((fun (q : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) ↦ q z) '' P) = p z ∧ ∀ q ∈ P, q z ≤ p z) ∧
                    (FANPOLY.LinearOnCones cs χ ω k fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                        sSup ((fun (q : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) ↦ q z) '' P)) ∧
                      FANPOLY.StrictlyConvex cs χ ω k fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                        sSup ((fun (q : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ) ↦ q z) '' P)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-coords"></a>
**`REM8.COORDS`** (line 2772). Section 9, the coordinates for `I_2(h)`.

```lean
def REM8.COORDS : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    Fintype.card B = 2 →
      ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          ∃ (i : B) (j : B),
            χ.colour i = false ∧
              χ.colour j = true ∧
                (∀ (x : B), x = i ∨ x = j) ∧
                  3 ≤ χ.order ∧
                    M.M i j = χ.order ∧
                      ∃ (e : ℤ → B →₀ ℝ),
                        (∀ (f : ℤ → B →₀ ℝ),
                            (f 0 = (1 / 2) • ω i ∧
                                f 1 = (1 / 2) • ω j ∧
                                  ∀ (q : ℤ), f (q - 1) + f (q + 1) = (2 * Real.cos (Real.pi / ↑χ.order)) • f q) ↔
                              f = e) ∧
                          0 < FANPLACE.ip M (e 0) (e 0) ∧
                            (∀ (p q : ℤ),
                                FANPLACE.ip M (e p) (e q) =
                                  Real.cos (↑(p - q) * (Real.pi / ↑χ.order)) * FANPLACE.ip M (e 0) (e 0)) ∧
                              (∀ (q : ℤ), e (q + ↑χ.order) = -e q) ∧
                                (∀ (q : ℤ),
                                    ((F16.CoxeterSystem.geometricRepresentation cs) (cs.simple i)) (e q) = e (2 - q) ∧
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (cs.simple j)) (e q) = e (-q)) ∧
                                  (∀ (w : W),
                                      ∃ (c : ℤ),
                                        (∀ (q : ℤ),
                                            ((F16.CoxeterSystem.geometricRepresentation cs) w) (e q) = e (q + 2 * c)) ∨
                                          ∀ (q : ℤ),
                                            ((F16.CoxeterSystem.geometricRepresentation cs) w) (e q) = e (-q + 2 * c)) ∧
                                    (∀ (c : ℤ),
                                        (∃ (w : W),
                                            ∀ (q : ℤ),
                                              ((F16.CoxeterSystem.geometricRepresentation cs) w) (e q) =
                                                e (q + 2 * c)) ∧
                                          ∃ (w : W),
                                            ∀ (q : ℤ),
                                              ((F16.CoxeterSystem.geometricRepresentation cs) w) (e q) =
                                                e (-q + 2 * c)) ∧
                                      (∀ (q : ℤ),
                                          ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (e q) =
                                            e (q + 2)) ∧
                                        ∀ (x : ℤ × B), FANPLACE.Pl χ x → FANPLACE.ll χ ω x = e x.1
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-pw"></a>
**`REM8.pw`** (line 2978). `x[r]`: the place at the time `t + rh` with the node `i` for even `r` and `i*` for odd `r`.

```lean
def REM8.pw : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (r : ℤ) (x : ℤ × B) ↦
  (x.1 + r * ↑χ.order, if r % 2 = 0 then x.2 else st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-shm"></a>
**`REM8.shm`** (line 2982). `sh_m x = x[m]⁺`: the shift of the Fuss parameter `m`; it adds `L = mh + 2` to the time.

```lean
def REM8.shm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x : ℤ × B) ↦
  ((REM8.pw χ st (↑m) x).1 + 2, (REM8.pw χ st (↑m) x).2)
```

Uses: [`REM8.pw`](VERIFY-DEFINITIONS-3.md#def-rem8-pw), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rem8-sameorbit"></a>
**`REM8.SameOrbit`** (line 2986). `x` and `x'` are lifts of one label: `x' = σ^k x` for an integer `k` (`n` steps of `σ` up from one of the two to the other).

```lean
def REM8.SameOrbit : {B : Type} → (ℤ × B → ℤ × B) → ℤ × B → ℤ × B → Prop :=
fun {B : Type} (σ : ℤ × B → ℤ × B) (x x' : ℤ × B) ↦ ∃ (n : ℕ), σ^[n] x = x' ∨ σ^[n] x' = x
```

<a id="def-rem8-mplaces"></a>
**`REM8.MPLACES`** (line 2989). Section 11.1, places and `m`-labels.

```lean
def REM8.MPLACES : Prop :=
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
              1 ≤ m →
                (∀ (x : ℤ × B),
                    FANPLACE.Pl χ x →
                      ∀ (r : ℤ),
                        FANPLACE.Pl χ (REM8.pw χ st r x) ∧
                          (∀ (r' : ℤ), REM8.pw χ st r' (REM8.pw χ st r x) = REM8.pw χ st (r + r') x) ∧
                            FANPLACE.dd χ (REM8.pw χ st r x) = (-1) ^ r • FANPLACE.dd χ x ∧
                              FANPLACE.ll χ ω (REM8.pw χ st r x) = (-1) ^ r • FANPLACE.ll χ ω x ∧
                                REM8.shm χ st 1 (REM8.pw χ st (-1) x) = (x.1 + 2, x.2)) ∧
                  (∀ (x y : ℤ × B),
                      FANPLACE.Pl χ x →
                        FANPLACE.Pl χ y →
                          (x.1 = y.1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = if x = y then 1 else 0) ∧
                            (0 ≤ y.1 - x.1 →
                                y.1 - x.1 ≤ ↑χ.order - 1 → 0 ≤ FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x)) ∧
                              (1 ≤ x.1 - y.1 →
                                  x.1 - y.1 ≤ ↑χ.order + 1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) ≤ 0) ∧
                                (↑χ.order + 1 ≤ x.1 - y.1 →
                                    x.1 - y.1 ≤ 2 * ↑χ.order + 1 →
                                      0 ≤ FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x)) ∧
                                  (y.1 - x.1 = -1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) ∧
                                    FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (y.1 + 2, y.2)) =
                                        -FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) ∧
                                      FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (REM8.shm χ st m y)) =
                                        -((-1) ^ m * FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x))) ∧
                    (Set.BijOn (REM8.shm χ st m) {x : ℤ × B | FANPLACE.Pl χ x} {x : ℤ × B | FANPLACE.Pl χ x} ∧
                        (∀ (x : ℤ × B),
                            FANPLACE.Pl χ x →
                              (REM8.shm χ st m x).1 = x.1 + (↑m * ↑χ.order + 2) ∧
                                FANPLACE.dd χ (REM8.shm χ st m x) =
                                    (-1) ^ m •
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                        (FANPLACE.dd χ x) ∧
                                  FANPLACE.ll χ ω (REM8.shm χ st m x) =
                                    (-1) ^ m •
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                        (FANPLACE.ll χ ω x)) ∧
                          ∀ (x : ℤ × B),
                            FANPLACE.Pl χ x →
                              ∀ (s : ℤ),
                                ∃! x' : ℤ × B,
                                  FANPLACE.Pl χ x' ∧
                                    REM8.SameOrbit (REM8.shm χ st m) x x' ∧
                                      s ≤ x'.1 ∧ x'.1 ≤ s + (↑m * ↑χ.order + 2) - 1) ∧
                      (∀ (x y x' y' : ℤ × B),
                          FANPLACE.Pl χ x →
                            FANPLACE.Pl χ y →
                              FANPLACE.Pl χ x' →
                                FANPLACE.Pl χ y' →
                                  ¬REM8.SameOrbit (REM8.shm χ st m) x y →
                                    REM8.SameOrbit (REM8.shm χ st m) x x' →
                                      REM8.SameOrbit (REM8.shm χ st m) y y' →
                                        0 ≤ x.1 - y.1 →
                                          x.1 - y.1 ≤ ↑m * ↑χ.order + 2 - 1 →
                                            (0 ≤ x'.1 - y'.1 →
                                                x'.1 - y'.1 ≤ ↑m * ↑χ.order + 2 - 1 →
                                                  (FANPLACE.ip M (FANPLACE.dd χ y') (FANPLACE.ll χ ω x') = 0 ↔
                                                    FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0)) ∧
                                              (0 ≤ y'.1 - x'.1 →
                                                y'.1 - x'.1 ≤ ↑m * ↑χ.order + 2 - 1 →
                                                  (FANPLACE.ip M (FANPLACE.dd χ x') (FANPLACE.ll χ ω y') = 0 ↔
                                                    FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0))) ∧
                        (∀ (S : Finset (ℤ × B)) (g : ℤ × B → ℝ) (b : ℤ × B),
                            (∀ a ∈ S, FANPLACE.Pl χ a) →
                              FANPLACE.Pl χ b →
                                FANPLACE.dd χ b = ∑ a ∈ S, g a • FANPLACE.dd χ a →
                                  FANPLACE.dd χ (REM8.shm χ st m b) =
                                    ∑ a ∈ S, g a • FANPLACE.dd χ (REM8.shm χ st m a)) ∧
                          ∀ (k₀ : ℤ),
                            (∀ (i : B), χ.colour i = false → FANPLACE.ll χ ω (0, i) = (1 / 2) • ω i) ∧
                              ∀ (j : B),
                                χ.colour j = true →
                                  FANPLACE.Pl χ (REM8.pw χ st k₀ (1, j)) ∧
                                    (REM8.pw χ st k₀ (1, j)).1 = k₀ * ↑χ.order + 1 ∧
                                      FANPLACE.ll χ ω (REM8.pw χ st k₀ (1, j)) = (-1) ^ k₀ • (1 / 2) • ω j
```

Uses: [`REM8.pw`](VERIFY-DEFINITIONS-3.md#def-rem8-pw), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`REM8.shm`](VERIFY-DEFINITIONS-3.md#def-rem8-shm), [`REM8.SameOrbit`](VERIFY-DEFINITIONS-3.md#def-rem8-sameorbit), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-costs"></a>
**`REM8.Costs`** (line 3041). The numbers `∑ c_x k_x` for the expressions `v = ∑ c_x d_x` with `c_x ≥ 0` and `s ≤ t_x ≤ s + h - 1`; `k` is any cost of the places.

```lean
def REM8.Costs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (ℤ × B → ℝ) → ℤ → (B →₀ ℝ) → Set ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (k : ℤ × B → ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  {r : ℝ |
    ∃ (c : ℤ × B → ℝ),
      (∀ (x : ℤ × B), 0 ≤ c x) ∧
        v = ∑ x ∈ FANWEIGHT.Win χ s, c x • FANPLACE.dd χ x ∧ r = ∑ x ∈ FANWEIGHT.Win χ s, c x * k x}
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANWEIGHT.Win`](VERIFY-DEFINITIONS-2.md#def-fanweight-win), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rem8-minima"></a>
**`REM8.MINIMA`** (line 3045). Section 11.3, the functions `W^ν_s`.

```lean
def REM8.MINIMA : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (φ : ℝ → ℝ) (ρ : B → ℝ),
          (∀ (j : ℝ), 1 ≤ j → j ≤ ↑χ.order → 0 < φ j) →
            (∀ (i : B), 0 < ρ i) →
              ∀ (s : ℤ),
                ∃ (Ws : (B →₀ ℝ) → ℝ),
                  (∀ (v : B →₀ ℝ),
                      FANPLACE.Nonneg χ ω s v →
                        IsLeast (REM8.Costs χ (fun (x : ℤ × B) ↦ ρ x.2 * φ (↑x.1 - ↑s + 1)) s v) (Ws v) ∧
                          (v ≠ 0 → 0 < Ws v) ∧ ∀ (r : ℝ), 0 ≤ r → Ws (r • v) = r * Ws v) ∧
                    ∀ (v v' : B →₀ ℝ), FANPLACE.Nonneg χ ω s v → FANPLACE.Nonneg χ ω s v' → Ws (v + v') ≤ Ws v + Ws v'
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`REM8.Costs`](VERIFY-DEFINITIONS-3.md#def-rem8-costs), [`FANPLACE.Nonneg`](VERIFY-DEFINITIONS-2.md#def-fanplace-nonneg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-bipart"></a>
**`REM8.BIPART`** (line 3065). Section 9.3, the bipartite case.

```lean
def REM8.BIPART : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (ξ : B → ℤ),
          (∀ (i : B), ξ i = if χ.colour i = true then 1 else 0) →
            (∃ (l : List B),
                (∀ (i : B), i ∈ l) ∧ l.Nodup ∧ FTACY.HeightOf M l ξ ∧ (List.map cs.simple l).prod = FANPLACE.gam χ) ∧
              ∀ (x : ℤ × B),
                (FANPLACE.Pl χ x ↔ 2 ∣ x.1 - ξ x.2) ∧
                  (FANPLACE.Pl χ x →
                    ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ ^ ((x.1 - ξ x.2) / 2)))
                          ((1 / 2) • ω x.2) =
                        FANPLACE.ll χ ω x ∧
                      FANPLACE.ll χ ω x -
                          ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.ll χ ω x) =
                        FANPLACE.dd χ x)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FTACY.HeightOf`](VERIFY-DEFINITIONS-2.md#def-ftacy-heightof), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-rem8-linkedat"></a>
**`REM8.LinkedAt`** (line 3518). Section 11.2.

```lean
def REM8.LinkedAt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → ℤ × B → (B →₀ ℝ) → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x x' : ℤ × B) (y y' : B →₀ ℝ) ↦
  ∃ (g : W),
    y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x) ∧
      y' = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x') ∧
        (x'.1 - x.1 ≤ ↑χ.order ∨ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω x') = 0)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-links"></a>
**`REM8.LINKS`** (line 3523). Section 11.2.

```lean
def REM8.LINKS : Prop :=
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
              1 ≤ m →
                ∀ (x x' : ℤ × B),
                  FANPLACE.Pl χ x →
                    FANPLACE.Pl χ x' →
                      (∀ (y y' : B →₀ ℝ),
                          REM8.LinkedAt χ ω (REM8.shm χ st m x) (REM8.shm χ st m x') ((-1) ^ m • y) ((-1) ^ m • y') ↔
                            REM8.LinkedAt χ ω x x' y y') ∧
                        ∀ (g : W),
                          x = x' ∨ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω x') = 0 →
                            REM8.LinkedAt χ ω x x'
                              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x))
                              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x'))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`REM8.LinkedAt`](VERIFY-DEFINITIONS-3.md#def-rem8-linkedat), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`REM8.shm`](VERIFY-DEFINITIONS-3.md#def-rem8-shm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-rem8-cseq"></a>
**`REM8.CSEQ`** (line 3545). Section 3.1, formula (3.Cs).

```lean
def REM8.CSEQ : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (s : ℤ) (A : Finset B),
  (∀ i ∈ A, FANPLACE.Pl χ (s, i)) →
    (∀ (i : B) (v : B →₀ ℝ),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ s * cs.simple i * (FANPLACE.Fs χ s)⁻¹)) v =
          v - FANPLACE.ip M (FANPLACE.dd χ (s, i)) v • FANPLACE.dd χ (s, i)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → FANPLACE.ip M (FANPLACE.dd χ (s, i)) (FANPLACE.dd χ (s, j)) = 0) ∧
        ∃ (h1 :
          (↑A).Pairwise fun (i j : B) ↦
            Commute (FANPLACE.Fs χ s * cs.simple i * (FANPLACE.Fs χ s)⁻¹)
              (FANPLACE.Fs χ s * cs.simple j * (FANPLACE.Fs χ s)⁻¹))
          (h2 : (↑A).Pairwise fun (i j : B) ↦ Commute (cs.simple i) (cs.simple j)) (h3 :
          (↑({i : B | χ.colour i = decide (s % 2 = 1)} \ A)).Pairwise fun (i j : B) ↦
            Commute (cs.simple i) (cs.simple j)),
          ∀ (Cs : W),
            Cs = A.noncommProd (fun (i : B) ↦ FANPLACE.Fs χ s * cs.simple i * (FANPLACE.Fs χ s)⁻¹) h1 →
              Cs * Cs = 1 ∧
                Cs = FANPLACE.Fs χ s * A.noncommProd cs.simple h2 * (FANPLACE.Fs χ s)⁻¹ ∧
                  Cs * FANPLACE.Fs χ (s + 1) =
                    FANPLACE.Fs χ s * ({i : B | χ.colour i = decide (s % 2 = 1)} \ A).noncommProd cs.simple h3
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl).

<a id="def-rem8-felts"></a>
**`REM8.FELTS`** (line 3568). Section 11.1, the elements of a facet.

```lean
def REM8.FELTS : Prop :=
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
              1 ≤ m →
                ∀ (s : ℤ) (C : Finset (ℤ × B)),
                  (∀ x ∈ C, FANPLACE.Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + (↑m * ↑χ.order + 2) - 1) →
                    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → y.1 ≤ x.1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) →
                      (∀ (A : Finset B),
                          (∀ (i : B), i ∈ A ↔ (s, i) ∈ C) →
                            ∀
                              (h1 :
                                (↑A).Pairwise fun (i j : B) ↦
                                  Commute (FANPLACE.Fs χ s * cs.simple i * (FANPLACE.Fs χ s)⁻¹)
                                    (FANPLACE.Fs χ s * cs.simple j * (FANPLACE.Fs χ s)⁻¹))
                              (Cs : W),
                              Cs =
                                  A.noncommProd (fun (i : B) ↦ FANPLACE.Fs χ s * cs.simple i * (FANPLACE.Fs χ s)⁻¹) h1 →
                                ∀ (g : W),
                                  ∀ a ∈ C,
                                    (s < a.1 →
                                        ((F16.CoxeterSystem.geometricRepresentation cs) (g * Cs)) (FANPLACE.ll χ ω a) =
                                          ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω a)) ∧
                                      (a.1 = s →
                                        ((F16.CoxeterSystem.geometricRepresentation cs) (g * Cs))
                                            (FANPLACE.ll χ ω (REM8.shm χ st m a)) =
                                          (-1) ^ m •
                                            ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω a))) ∧
                        (LinearIndependent ℝ fun (a : ↥C) ↦ FANPLACE.ll χ ω ↑a) ∧
                          (LinearIndependent ℝ fun (a : ↥C) ↦ FANPLACE.dd χ ↑a) ∧
                            (C.card = Fintype.card B →
                              ∀ (g g' : W),
                                (∀ a ∈ C,
                                    ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω a) =
                                      ((F16.CoxeterSystem.geometricRepresentation cs) g') (FANPLACE.ll χ ω a)) →
                                  g = g')
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`FANPLACE.Fs`](VERIFY-DEFINITIONS.md#def-fanplace-fs), [`REM8.shm`](VERIFY-DEFINITIONS-3.md#def-rem8-shm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-deter"></a>
**`REM8.DETER`** (line 3597). Section 11.2, text after Lemma 11.6.

```lean
def REM8.DETER : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (m : ℕ),
          1 ≤ m →
            ∀ (b : ℤ × B) (C : Finset (ℤ × B)),
              FANPLACE.Pl χ b →
                (∀ x ∈ C, FANPLACE.Pl χ x ∧ b.1 - (↑m * ↑χ.order + 2) + 1 ≤ x.1 ∧ x.1 ≤ b.1) →
                  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → y.1 ≤ x.1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) →
                    C.card = Fintype.card B →
                      ∀ (f : W) (y' : B →₀ ℝ),
                        (∀ a ∈ C,
                            REM8.LinkedAt χ ω a b
                              (((F16.CoxeterSystem.geometricRepresentation cs) f) (FANPLACE.ll χ ω a)) y') →
                          (∀ a ∈ C,
                              FANPLACE.ip M (((F16.CoxeterSystem.geometricRepresentation cs) f) (FANPLACE.ll χ ω a))
                                  y' =
                                FANPLACE.ip M (FANPLACE.ll χ ω a) (FANPLACE.ll χ ω b)) ∧
                            y' = ((F16.CoxeterSystem.geometricRepresentation cs) f) (FANPLACE.ll χ ω b)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`REM8.LinkedAt`](VERIFY-DEFINITIONS-3.md#def-rem8-linkedat), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-laurent"></a>
**`REM8.LAURENT`** (line 3817). Section 11.3, the corollary `G(z) K(z⁻¹) = 1` for `sh_m`.

```lean
def REM8.LAURENT : Prop :=
∀ (B : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (G K : Matrix B B ℝ) (t T : B → ℤ) (n E : B → B → ℤ) (L : ℤ),
  (∀ (i j : B), E i j = T j + 1 - (t i + n i j * L)) →
    ∀ (bt : B → ℤ → B × ℤ →₀ ℝ),
      (∀ (j : B) (l : ℤ), bt j l = ∑ i : B, G i j • fun₀ | (i, l + n i j) => 1) →
        (∀ (i : B) (l : ℤ), (fun₀ | (i, l) => 1) = ∑ j : B, K j i • bt j (l - n i j)) →
          ((Matrix.of fun (i j : B) ↦ LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j)) *
                Matrix.of fun (j i : B) ↦ LaurentPolynomial.C (K j i) * LaurentPolynomial.T (-E i j)) =
              1 ∧
            G.det ≠ 0 ∧
              ∃ (e : ℤ),
                (Matrix.of fun (i j : B) ↦ LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j)).det =
                  LaurentPolynomial.C G.det * LaurentPolynomial.T e
```

<a id="def-rem8-coord"></a>
**`REM8.COORD`** (line 3840). Section 11.3, the coordinates of `Up w` and `Dn w` for `sh_m` (the lemma of Section 4.3 "holds with the same proof").

```lean
def REM8.COORD : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ),
      F74.IsFundamentalWeights M ω →
        ∀ (s : ℤ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
          (∀ x ∈ Z, FANPLACE.Pl χ x) →
            (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → y.1 ≤ x.1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) →
              ((∀ x ∈ Z, s ≤ x.1 ∧ x.1 ≤ s + ↑χ.order) →
                  ∀ (y : ℤ × B),
                    FANPLACE.Pl χ y →
                      y.1 = s + 1 ∨ y.1 = s + 2 →
                        FANPLACE.ip M (∑ b ∈ Z with b.1 ≠ s, e b • FANPLACE.dd χ b) (FANPLACE.ll χ ω y) =
                          if y.1 = s + 2 ∧ (s, y.2) ∈ Z then 0
                          else FANPLACE.ip M (∑ b ∈ Z, e b • FANPLACE.dd χ b) (FANPLACE.ll χ ω y)) ∧
                ((∀ x ∈ Z, s - 1 - ↑χ.order ≤ x.1 ∧ x.1 ≤ s - 1) →
                  ∀ (y : ℤ × B),
                    FANPLACE.Pl χ y →
                      y.1 = s - 1 ∨ y.1 = s →
                        FANPLACE.ip M (∑ a ∈ Z with a.1 ≠ s - 1, e a • FANPLACE.dd χ a) (FANPLACE.ll χ ω y) =
                          if y.1 = s - 1 ∧ y ∈ Z then 0
                          else FANPLACE.ip M (∑ a ∈ Z, e a • FANPLACE.dd χ a) (FANPLACE.ll χ ω y))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rem8-alex"></a>
**`REM8.ALEX`** (line 4058). Section 6.1, (6.2): Alexander duality for the complex of a complete simplicial fan.

```lean
def REM8.ALEX : Prop :=
(∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ ↥E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    F74.IsCompleteFan E ρ Φ →
      Nonempty (↑(P5C511S.Realization Φ) ≃ₜ ↑(Metric.sphere 0 1)) ∧
        (Module.finrank ℝ ↥E = 0 → Φ = {∅}) ∧
          ∀ (P₁ P₂ : Finset ι),
            Disjoint P₁ P₂ →
              F16.verts Φ = P₁ ∪ P₂ →
                (∀ (i : ℤ),
                    Nonempty
                      (F1.homology (F1.induced Φ P₁) i ≃ₗ[ℤ]
                        F1.cohomology (F1.induced Φ P₂) (↑(Module.finrank ℝ ↥E) - 2 - i))) ∧
                  P5C511S.Realization (F1.induced Φ P₂) ⊆
                      P5C511S.Realization Φ \ P5C511S.Realization (F1.induced Φ P₁) ∧
                    ∃ (H :
                      C(↑unitInterval × ↑(P5C511S.Realization Φ \ P5C511S.Realization (F1.induced Φ P₁)),
                        ↑(P5C511S.Realization Φ \ P5C511S.Realization (F1.induced Φ P₁)))),
                      (∀ (x : ↑(P5C511S.Realization Φ \ P5C511S.Realization (F1.induced Φ P₁))), H (0, x) = x) ∧
                        (∀ (x : ↑(P5C511S.Realization Φ \ P5C511S.Realization (F1.induced Φ P₁))),
                            ↑(H (1, x)) ∈ P5C511S.Realization (F1.induced Φ P₂)) ∧
                          ∀ (t : ↑unitInterval) (x : ↑(P5C511S.Realization Φ \ P5C511S.Realization (F1.induced Φ P₁))),
                            ↑x ∈ P5C511S.Realization (F1.induced Φ P₂) → H (t, x) = x) ∧
  Nonempty (F1.homology {∅} (-1) ≃ₗ[ℤ] ℤ)
```

Uses: [`F1.cohomology`](VERIFY-DEFINITIONS.md#def-f1-cohomology), [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`F1.Cochains`](VERIFY-DEFINITIONS.md#def-f1-cochains), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`P5C511S.Realization`](VERIFY-DEFINITIONS.md#def-p5c511s-realization), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F1.cobd`](VERIFY-DEFINITIONS.md#def-f1-cobd), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-rem8-hcm"></a>
**`REM8.HCM`** (line 4250). Section 7.1, the remark after Theorem 7.1: for `Y = V` the complex is even homotopy Cohen-Macaulay.

```lean
def REM8.HCM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      F1.IsPure (F16.cpf cs χ) ∧ F1.dim (F16.cpf cs χ) + 1 = ↑(Fintype.card B) ∧ REM8.IsHCM (F16.cpf cs χ)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`REM8.IsHCM`](VERIFY-DEFINITIONS.md#def-rem8-ishcm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-rem8-flab"></a>
**`REM8.fLab`** (line 4795). the label (root, colour) of a vertex of `CPF^(m)(W)`: the projection `p` of [JosuatVerges2026, Theorem 1.2].

```lean
def REM8.fLab : {B : Type} → FUSS.FussVtx B → (B →₀ ℝ) × ℕ :=
fun {B : Type} (v : FUSS.FussVtx B) ↦ (v.root, v.colour)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-rem8-isautv"></a>
**`REM8.IsAutV`** (line 4798). a permutation `T` of the vertices is an automorphism of the complex `K`: a set of vertices is a face if and only if its image is a face.

```lean
def REM8.IsAutV.{u_1} : {V : Type u_1} →
  [inst : LinearOrder V] → (K : Finset (Finset V)) → Equiv.Perm ↥(F16.verts K) → Prop :=
fun {V : Type u_1} [LinearOrder V] (K : Finset (Finset V)) (T : Equiv.Perm ↥(F16.verts K)) ↦
  ∀ (f : Finset ↥(F16.verts K)),
    Finset.image (fun (v : ↥(F16.verts K)) ↦ ↑(T v)) f ∈ K ↔ Finset.image (fun (v : ↥(F16.verts K)) ↦ ↑v) f ∈ K
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-rem8-comw"></a>
**`REM8.ComW`** (line 4802). `T` commutes with the action of `W`.

```lean
def REM8.ComW : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (X : Finset (FUSS.FussVtx B)) → Equiv.Perm ↥X → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Finset (FUSS.FussVtx B))
    (T : Equiv.Perm ↥X) ↦
  ∀ (w : W) (v : ↥X) (h : R3EVEN.fuAct cs w ↑v ∈ X), ↑(T ⟨R3EVEN.fuAct cs w ↑v, h⟩) = R3EVEN.fuAct cs w ↑(T v)
```

Uses: [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-rem8-uniq"></a>
**`REM8.UNIQ`** (line 4806). Section 9.2, text on the automorphisms of Josuat-Vergès.

```lean
def REM8.UNIQ : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∃ (R : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))) (S₁ : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
          (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))) (b : Bool),
              (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2)))
                  ((ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m b ↑v)) =
                FUSSRAY.ray χ m b ↑(R v)) ∧
            (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                FUSSRAY.cj (FUSSRAY.ray χ m false ↑v) = FUSSRAY.ray χ m false ↑(S₁ v)) ∧
              (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                  FUSSRAY.cj (FUSSRAY.ray χ m true ↑v) = FUSSRAY.ray χ m true ↑((R⁻¹ * S₁) v)) ∧
                REM8.IsAutV (P1OF.cpfL cs χ m) R ∧
                  REM8.IsAutV (P1OF.cpfL cs χ m) S₁ ∧
                    REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) R ∧
                      REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) S₁ ∧
                        (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))), ↑(R⁻¹ v) = R3EVEN.fuR χ m ↑v) ∧
                          (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))), ↑(((R ^ m)⁻¹ * S₁) v) = R3EVEN.fuS χ m ↑v) ∧
                            R⁻¹ ^ (m * χ.order + 2) = 1 ∧
                              ((R ^ m)⁻¹ * S₁) ^ 2 = 1 ∧
                                (R⁻¹ * ((R ^ m)⁻¹ * S₁)) ^ 2 = 1 ∧
                                  (2 ≤ Fintype.card B →
                                    (∀ (T T' : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
                                        REM8.IsAutV (P1OF.cpfL cs χ m) T →
                                          REM8.IsAutV (P1OF.cpfL cs χ m) T' →
                                            REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) T →
                                              REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) T' →
                                                (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                                    REM8.fLab ↑(T' v) = REM8.fLab ↑(T v)) →
                                                  ∃ z ∈ Subgroup.center W,
                                                    ∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                                      ↑(T' v) = R3EVEN.fuAct cs z ↑(T v)) ∧
                                      ∀ (R' S' : Equiv.Perm ↥(F16.verts (P1OF.cpfL cs χ m))),
                                        REM8.IsAutV (P1OF.cpfL cs χ m) R' →
                                          REM8.IsAutV (P1OF.cpfL cs χ m) S' →
                                            REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) R' →
                                              REM8.ComW cs (F16.verts (P1OF.cpfL cs χ m)) S' →
                                                (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                                    REM8.fLab ↑(R' v) = REM8.fLab (R3EVEN.fuR χ m ↑v)) →
                                                  (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                                      REM8.fLab ↑(S' v) = REM8.fLab (R3EVEN.fuS χ m ↑v)) →
                                                    ∃ z ∈ Subgroup.center W,
                                                      ∃ z' ∈ Subgroup.center W,
                                                        (∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                                            ↑(R' v) = R3EVEN.fuAct cs z (R3EVEN.fuR χ m ↑v)) ∧
                                                          ∀ (v : ↥(F16.verts (P1OF.cpfL cs χ m))),
                                                            ↑(S' v) = R3EVEN.fuAct cs z' (R3EVEN.fuS χ m ↑v))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`REM8.ComW`](VERIFY-DEFINITIONS-3.md#def-rem8-comw), [`R3EVEN.fuS`](VERIFY-DEFINITIONS.md#def-r3even-fus), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSSRAY.cj`](VERIFY-DEFINITIONS.md#def-fussray-cj), [`REM8.fLab`](VERIFY-DEFINITIONS-3.md#def-rem8-flab), [`R3EVEN.fuR`](VERIFY-DEFINITIONS.md#def-r3even-fur), [`REM8.IsAutV`](VERIFY-DEFINITIONS-3.md#def-rem8-isautv), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY-DEFINITIONS.md#def-fussray-ray), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Rhoint.lean`

<a id="def-c86-cm"></a>
**`C86.cM`** (line 17). the matrix of `w` on `V = ℂ^n` in the standard coordinates.

```lean
def C86.cM : {n : ℕ} →
  (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) → ↥W → Matrix (Fin n) (Fin n) ℂ :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (w : ↥W) ↦
  Matrix.of fun (i j : Fin n) ↦ ↑((↑w (EuclideanSpace.single j 1)).ofLp i)
```

<a id="def-c86-rpark"></a>
**`C86.RPark`** (line 20). Rhoades's noncrossing parking functions of Fuss parameter `k`: a coset `w W_X`, `X = Fix v_0`, and an `ℓ_T`-additive factorization `c = v_0 v_1 ... v_k`.

```lean
def C86.RPark : {n : ℕ} →
  (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) →
    ↥W → (k : ℕ) → Set (Set ↥W × (Fin (k + 1) → ↥W)) :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : ↥W) (k : ℕ) ↦
  {a : Set ↥W × (Fin (k + 1) → ↥W) |
    (∃ (u : ↥W), a.1 = NCCount.coset W u (a.2 0)) ∧
      (List.ofFn a.2).prod = c ∧ ∑ i : Fin (k + 1), NCCount.refLen W (a.2 i) = NCCount.refLen W c}
```

Uses: [`NCCount.refLen`](VERIFY-DEFINITIONS-3.md#def-nccount-reflen), [`NCCount.coset`](VERIFY-DEFINITIONS-3.md#def-nccount-coset).

<a id="def-c86-rgen"></a>
**`C86.Rgen`** (line 25). his generator `g` of the cyclic group of order `k h`, `k = m + 1`: `g.[w; v_0, ..., v_k] = [w u_k c⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(k-1)]` with `u_k = v_0 ... v_(k-1)` and `b = c v_k c⁻¹`.

```lean
def C86.Rgen : {n : ℕ} →
  (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) →
    ↥W → {m : ℕ} → Set ↥W × (Fin (m + 2) → ↥W) → Set ↥W × (Fin (m + 2) → ↥W) :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : ↥W) {m : ℕ}
    (a : Set ↥W × (Fin (m + 2) → ↥W)) ↦
  ({g : ↥W | ∃ t ∈ a.1, g = t * ((List.ofFn (Fin.init a.2)).prod * c⁻¹)},
    Fin.cons (c * a.2 (Fin.last (m + 1)) * c⁻¹ * a.2 0 * (c * a.2 (Fin.last (m + 1)) * c⁻¹)⁻¹)
      (Fin.cons (c * a.2 (Fin.last (m + 1)) * c⁻¹) fun (i : Fin m) ↦ a.2 i.succ.castSucc))
```

<a id="def-c86-ract"></a>
**`C86.Ract`** (line 32). the action of `W` on the coset.

```lean
def C86.Ract : {n : ℕ} →
  (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) →
    ↥W → {k : ℕ} → Set ↥W × (Fin k → ↥W) → Set ↥W × (Fin k → ↥W) :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (w : ↥W) {k : ℕ}
    (a : Set ↥W × (Fin k → ↥W)) ↦
  ({g : ↥W | ∃ t ∈ a.1, g = w * t}, a.2)
```

## File `Library/Steps/Rotcm.lean`

<a id="def-rotcm-rowl"></a>
**`ROTCM.rowL`** (line 61). the linear map `z ↦ exp(2πi j/(h + 2)) · u z` of `V ⊗ ℂ`, for `p = (j, u)`.

```lean
def ROTCM.rowL : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ × W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : ℕ × W) ↦
  ROTCM.rotL B (2 * Real.pi * ↑p.1 / (↑χ.order + 2)) ∘ₗ
    ((F16.CoxeterSystem.geometricRepresentation cs) p.2).prodMap ((F16.CoxeterSystem.geometricRepresentation cs) p.2)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rotcm-rowfix"></a>
**`ROTCM.rowFix`** (line 67). the common fixed space in `V ⊗ ℂ` of the maps of `H` (a real vector space).

```lean
def ROTCM.rowFix : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℕ × W) → Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (H : Set (ℕ × W)) ↦
  ⨅ p ∈ H, (ROTCM.rowL χ p - 1).ker
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTCM.rowL`](VERIFY-DEFINITIONS-3.md#def-rotcm-rowl).

<a id="def-rotcm-liftxi"></a>
**`ROTCM.liftXi`** (line 909). the liftXi of a vertex map to the doubled complex: the same map on both copies.

```lean
def ROTCM.liftXi : {B : Type} → (F16.CPFVtx B → F16.CPFVtx B) → F74.XiVtx B → F74.XiVtx B :=
fun {B : Type} (T : F16.CPFVtx B → F16.CPFVtx B) (v : F74.XiVtx B) ↦ { half := v.half, vtx := T v.vtx }
```

Uses: [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx).

## File `Library/Steps/Rothom.lean`

<a id="def-rothom-the"></a>
**`ROTHOM.thE`** (line 841). `V_ℂ = V × V` as a real space: `(x, y)` is `x + i y`.

```lean
def ROTHOM.thE : (B : Type) → ROTHOM.VC B ≃ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) ↦
  TensorProduct.congr Complex.equivRealProdLm (LinearEquiv.refl ℝ (B →₀ ℝ)) ≪≫ₗ
    (TensorProduct.prodLeft ℝ ℝ ℝ ℝ (B →₀ ℝ) ≪≫ₗ
      (TensorProduct.lid ℝ (B →₀ ℝ)).prodCongr (TensorProduct.lid ℝ (B →₀ ℝ)))
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc).

## File `Library/Steps/Rothty.lean`

<a id="def-rothty-half"></a>
**`ROTHTY.HALF`** (line 37). Then for each face `σ` of `X` the link of `σ` in `X` has dimension `n0 - |σ| - 1` and is homotopy equivalent to a wedge of spheres of this dimension; the number of the spheres is the absolute value of the reduced Euler number.

```lean
def ROTHTY.HALF : Prop :=
∀ (U ι : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℝ U] [inst_2 : LinearOrder ι] (E : Submodule ℝ U)
  (ρ : ι → U) (Φ : Finset (Finset ι)),
  F74.IsCompleteFan E ρ Φ →
    ∀ (A0 A1 : Finset ι) (n0 n1 : ℕ),
      (∀ c ∈ Φ, c ⊆ A0 ∪ A1) →
        Disjoint A0 A1 →
          (∀ c ∈ Φ, c ⊆ A0 → c.card ≤ n0) →
            (∀ c ∈ Φ, c ⊆ A1 → c.card ≤ n1) →
              n0 + n1 = Module.finrank ℝ ↥E →
                (∀ σ ∈ F1.induced Φ A0,
                    σ.card ≤ n0 ∧
                      F1.dim (F1.link (F1.induced Φ A0) σ) = ↑n0 - ↑σ.card - 1 ∧
                        Nonempty
                          (ContinuousMap.HomotopyEquiv (P7C55S.Realization (F1.link (F1.induced Φ A0) σ))
                            (P7C55S.SphereWedge (↑n0 - ↑σ.card - 1)
                              (LCTRE.rchi (F1.link (F1.induced Φ A0) σ)).natAbs))) ∧
                  REM8.IsHCM (F1.induced Φ A0)
```

Uses: [`P7C55S.SphereWedge`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedge), [`P7C55S.complexOf`](VERIFY-DEFINITIONS.md#def-p7c55s-complexof), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`F74.IsCompleteFan`](VERIFY-DEFINITIONS.md#def-f74-iscompletefan), [`REM8.IsHCM`](VERIFY-DEFINITIONS.md#def-rem8-ishcm), [`P7C55S.sphereWedgeTop`](VERIFY-DEFINITIONS.md#def-p7c55s-spherewedgetop), [`P7C55S.Realization`](VERIFY-DEFINITIONS.md#def-p7c55s-realization), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.induced`](VERIFY-DEFINITIONS.md#def-f1-induced), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-rothty-rowsm"></a>
**`ROTHTY.ROWSM`** (line 69). 

```lean
def ROTHTY.ROWSM : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (D : Set W) (H : Set (ℕ × W)),
          ROTHTY.WEDGES (ROTCM.orbitS (FUSSRAY.cpfmOn cs χ m (ROTCM.fixSet cs D)) (FUSSRAY.rotT χ m '' H))
            (Module.finrank ℂ ↥(ROTLEV.EM cs χ m D H)) (m * χ.order)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`ROTHTY.WEDGES`](VERIFY-DEFINITIONS.md#def-rothty-wedges), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTLEV.EM`](VERIFY-DEFINITIONS-3.md#def-rotlev-em), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rothty-rowsm2"></a>
**`ROTHTY.ROWSM2`** (line 74). 

```lean
def ROTHTY.ROWSM2 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (D : Set W) (H : Set (ℕ × W)),
          ROTHTY.WEDGES
            (ROTCM.orbitS (FUSSFAN.cpfMOn cs χ m (ROTCM.fixSet cs D)) (FUSSRAY.rotT (FUSSFAN.exch χ) m '' H))
            (Module.finrank ℂ ↥(ROTLEV.EM cs (FUSSFAN.exch χ) m D H)) (m * (FUSSFAN.exch χ).order)
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`ROTHTY.WEDGES`](VERIFY-DEFINITIONS.md#def-rothty-wedges), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTLEV.EM`](VERIFY-DEFINITIONS-3.md#def-rotlev-em), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FUSSFAN.cpfMOn`](VERIFY-DEFINITIONS-2.md#def-fussfan-cpfmon), [`FUSSFAN.exch`](VERIFY-DEFINITIONS-2.md#def-fussfan-exch), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Rotlev.lean`

<a id="def-rotlev-eigc"></a>
**`ROTLEV.EigC`** (line 24). the eigenspace `{ x ∈ V_ℂ : w x = exp(2πi j/(mh + 2)) x }` of a pair `p = (j, w)`; `V_ℂ = ℂ ⊗ V`, `h` is the order of the Coxeter element (`χ.order`).

```lean
def ROTLEV.EigC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℕ × W → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℕ × W) ↦
  Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2))
    (Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 / (↑m * ↑χ.order + 2)))
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rotlev-em"></a>
**`ROTLEV.EM`** (line 29). the space `E(D, H)` of the `x ∈ V_ℂ` with `g x = x` for each `g ∈ D` and `w x = exp(2πi j/(mh + 2)) x` for each `(j, w) ∈ H`.

```lean
def ROTLEV.EM : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set W → Set (ℕ × W) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (D : Set W) (H : Set (ℕ × W)) ↦
  (⨅ g ∈ D, Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) g)) 1) ⊓
    ⨅ p ∈ H, ROTLEV.EigC cs χ m p
```

Uses: [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLEV.EigC`](VERIFY-DEFINITIONS-3.md#def-rotlev-eigc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-rotlev-nrm"></a>
**`ROTLEV.Nrm`** (line 33). the map `R^k w`, `g = (k, w)`, normalises the set of the maps `R^j u`, `(j, u) ∈ H`, on the vertices of the complex `Y`: for each `p ∈ H` there is `p' ∈ H` with `p g = g p'` as maps on the vertices of `Y`.

```lean
def ROTLEV.Nrm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Finset (Finset (FUSS.FussVtx B)) → Set (ℕ × W) → ℕ × W → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (Y : Finset (Finset (FUSS.FussVtx B))) (H : Set (ℕ × W)) (g : ℕ × W) ↦
  ∀ p ∈ H,
    ∃ p' ∈ H, ∀ v ∈ F16.verts Y, FUSSRAY.rotT χ m p (FUSSRAY.rotT χ m g v) = FUSSRAY.rotT χ m g (FUSSRAY.rotT χ m p' v)
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-rotlev-claims"></a>
**`ROTLEV.CLAIMS`** (line 38). Let `K` be the orbit complex of the maps `R^j u`, `(j, u) ∈ H`, on `Y`, let `E = E(D, H)` and `s = dim_ℂ E`.

```lean
def ROTLEV.CLAIMS : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → ℕ → Finset (Finset (FUSS.FussVtx B)) → Set W → Set (ℕ × W) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (Y : Finset (Finset (FUSS.FussVtx B))) (D : Set W) (H : Set (ℕ × W)) ↦
  ROTHOM.HOM (ROTCM.orbitS Y (FUSSRAY.rotT χ m '' H)) (Module.finrank ℂ ↥(ROTLEV.EM cs χ m D H)) (m * χ.order) ∧
    ∀ (k : ℕ) (w : W),
      ROTLEV.Nrm χ m Y H (k, w) →
        (∀ y ∈ ROTCM.fixSet cs D, ((F16.CoxeterSystem.geometricRepresentation cs) w) y ∈ ROTCM.fixSet cs D) →
          ROTHOM.TRACE (ROTCM.orbitS Y (FUSSRAY.rotT χ m '' H)) (FUSSRAY.rotT χ m (k, w))
            (Module.finrank ℂ ↥(ROTLEV.EM cs χ m D H))
            (Module.finrank ℂ ↥(ROTLEV.EM cs χ m D H ⊓ ROTLEV.EigC cs χ m (k, w))) (m * χ.order)
```

Uses: [`ROTHOM.TRACE`](VERIFY-DEFINITIONS.md#def-rothom-trace), [`ROTLEV.Nrm`](VERIFY-DEFINITIONS-3.md#def-rotlev-nrm), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLEV.EigC`](VERIFY-DEFINITIONS-3.md#def-rotlev-eigc), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTLEV.EM`](VERIFY-DEFINITIONS-3.md#def-rotlev-em), [`ROTHOM.HOM`](VERIFY-DEFINITIONS.md#def-rothom-hom), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Rotlinks.lean`

<a id="def-rotlinks-cmr"></a>
**`ROTLINKS.CMR`** (line 346). What is claimed for a complex `K`, the number `s` (`s - 1` is the dimension) and the rank `n`: `K` is pure and Cohen-Macaulay over `ℤ`, `dim K = s - 1`; its reduced Euler number is `-(-1)^s n`; its reduced integer homology in degree `s - 1` is free of finite rank `n`, and it is zero in each other degree.

```lean
def ROTLINKS.CMR : {V : Type} → [LinearOrder V] → Finset (Finset V) → ℕ → ℕ → Prop :=
fun {V : Type} [LinearOrder V] (K : Finset (Finset V)) (s n : ℕ) ↦
  (F1.IsPure K ∧ F1.IsCM K ∧ F1.dim K = ↑s - 1) ∧
    LCTRE.rchi K = -(-1) ^ s * ↑n ∧
      (Module.Free ℤ (F1.homology K (↑s - 1)) ∧
          Module.Finite ℤ (F1.homology K (↑s - 1)) ∧ Module.finrank ℤ (F1.homology K (↑s - 1)) = n) ∧
        ∀ (i : ℤ), i ≠ ↑s - 1 → Subsingleton (F1.homology K i)
```

Uses: [`F1.Chains`](VERIFY-DEFINITIONS.md#def-f1-chains), [`F1.homology`](VERIFY-DEFINITIONS.md#def-f1-homology), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`F1.faces`](VERIFY-DEFINITIONS.md#def-f1-faces), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F1.bd`](VERIFY-DEFINITIONS.md#def-f1-bd).

<a id="def-rotlinks-linksplit"></a>
**`ROTLINKS.LinkSplit`** (line 601). The splitting of the link of a face `t` of `P(W)`.

```lean
structure ROTLINKS.LinkSplit (Q : F18.CoxFactor) (t : Finset (F16.CPFVtx Q.B)) (pres : F18.ParaPres Q.B Q.G)
  (Φ : F18.PVtx pres → F16.CPFVtx Q.B) : Prop
number of parameters: 4
fields:
  ROTLINKS.LinkSplit.mem : t ∈ F16.cpf Q.cs Q.chi
  ROTLINKS.LinkSplit.para : F18.IsParaPres Q.cs Q.chi t pres
  ROTLINKS.LinkSplit.rank : F18.rankP pres + t.card = Fintype.card Q.B
  ROTLINKS.LinkSplit.bij : Set.BijOn Φ ↑(F16.verts (F18.cpfP pres)) ↑(F16.verts (F1.link (F16.cpf Q.cs Q.chi) t))
  ROTLINKS.LinkSplit.face : ∀ s ⊆ F16.verts (F18.cpfP pres),
      s ∈ F18.cpfP pres ↔ Finset.image Φ s ∈ F1.link (F16.cpf Q.cs Q.chi) t
  ROTLINKS.LinkSplit.eqv : ∀ (g : (k : Fin pres.r) → (pres.Q k).G),
      ∀ x ∈ F16.verts (F18.cpfP pres), Φ (F18.pact pres g x) = F16.act Q.cs (F18.pelt pres g) (Φ x)
constructor:
  ROTLINKS.LinkSplit.mk {Q : F18.CoxFactor} {t : Finset (F16.CPFVtx Q.B)} {pres : F18.ParaPres Q.B Q.G}
    {Φ : F18.PVtx pres → F16.CPFVtx Q.B} (mem : t ∈ F16.cpf Q.cs Q.chi) (para : F18.IsParaPres Q.cs Q.chi t pres)
    (rank : F18.rankP pres + t.card = Fintype.card Q.B)
    (bij : Set.BijOn Φ ↑(F16.verts (F18.cpfP pres)) ↑(F16.verts (F1.link (F16.cpf Q.cs Q.chi) t)))
    (face : ∀ s ⊆ F16.verts (F18.cpfP pres), s ∈ F18.cpfP pres ↔ Finset.image Φ s ∈ F1.link (F16.cpf Q.cs Q.chi) t)
    (eqv :
      ∀ (g : (k : Fin pres.r) → (pres.Q k).G),
        ∀ x ∈ F16.verts (F18.cpfP pres), Φ (F18.pact pres g x) = F16.act Q.cs (F18.pelt pres g) (Φ x)) :
    ROTLINKS.LinkSplit Q t pres Φ
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.cpfP`](VERIFY-DEFINITIONS-2.md#def-f18-cpfp), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`F18.pelt`](VERIFY-DEFINITIONS-2.md#def-f18-pelt), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F18.IsParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-isparapres), [`F18.rankP`](VERIFY-DEFINITIONS-2.md#def-f18-rankp), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F18.pact`](VERIFY-DEFINITIONS-2.md#def-f18-pact), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-rotlinks-lkpart"></a>
**`ROTLINKS.lkPart`** (line 612). The part of the link of `t` over the component `c`: the faces of the link all of whose vertices are fixed by each of the other factors `P_(c')`, `c' ≠ c`.

```lean
def ROTLINKS.lkPart : (Q : F18.CoxFactor) →
  Finset (F16.CPFVtx Q.B) → (pres : F18.ParaPres Q.B Q.G) → Fin pres.r → Finset (Finset (F16.CPFVtx Q.B)) :=
fun (Q : F18.CoxFactor) (t : Finset (F16.CPFVtx Q.B)) (pres : F18.ParaPres Q.B Q.G) (c : Fin pres.r) ↦
  {s ∈ F1.link (F16.cpf Q.cs Q.chi) t |
    ∀ v ∈ s, ∀ (c' : Fin pres.r), c' ≠ c → ∀ (g : (pres.Q c').G), F16.act Q.cs ((pres.iota c') g) v = v}
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-rotlinks-iscompperm"></a>
**`ROTLINKS.IsCompPerm`** (line 757). the rule that ties `π` to the map: `u P_c u⁻¹ ⊆ P_(π c)`.

```lean
def ROTLINKS.IsCompPerm : (Q : F18.CoxFactor) → (pres : F18.ParaPres Q.B Q.G) → Q.G → Equiv.Perm (Fin pres.r) → Prop :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (u : Q.G) (π : Equiv.Perm (Fin pres.r)) ↦
  ∀ (c : Fin pres.r) (g : (pres.Q c).G), ∃ (g' : (pres.Q (π c)).G), u * (pres.iota c) g * u⁻¹ = (pres.iota (π c)) g'
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-rotlinks-vcc"></a>
**`ROTLINKS.VcC`** (line 990). The complex space of the component `c`: `(V_c)_ℂ ⊆ V_ℂ` is spanned by the roots `y α_(e_c(i))`, `i ∈ B_c`, of the factor `P_c`.

```lean
def ROTLINKS.VcC : (Q : F18.CoxFactor) → (pres : F18.ParaPres Q.B Q.G) → Fin pres.r → Submodule ℂ (ROTHOM.VC Q.B) :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (c : Fin pres.r) ↦
  Submodule.span ℂ
    (Set.range fun (i : (pres.Q c).B) ↦
      1 ⊗ₜ[ℝ] ((F16.CoxeterSystem.geometricRepresentation Q.cs) pres.y) (F16.simpleRoot (pres.e c i)))
```

Uses: [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-rotlinks-sc"></a>
**`ROTLINKS.sC`** (line 995). `s_c`: the dimension of the space of the `x ∈ (V_c)_ℂ` with `ζ^(2 j) u x = x`, for `p = (j, u)`.

```lean
def ROTLINKS.sC : (Q : F18.CoxFactor) → (pres : F18.ParaPres Q.B Q.G) → Fin pres.r → ℕ × Q.G → ℕ :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (c : Fin pres.r) (p : ℕ × Q.G) ↦
  Module.finrank ℂ ↥((ROTHOM.linC Q.chi p - 1).ker ⊓ ROTLINKS.VcC Q pres c)
```

Uses: [`ROTHOM.linC`](VERIFY-DEFINITIONS.md#def-rothom-linc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`ROTLINKS.VcC`](VERIFY-DEFINITIONS-3.md#def-rotlinks-vcc).

<a id="def-rotlinks-powp"></a>
**`ROTLINKS.powP`** (line 1236). the pair of the power `T^r` of `T = R^j ∘ u`, `p = (j, u)`.

```lean
def ROTLINKS.powP : {W : Type} → [Group W] → ℕ × W → ℕ → ℕ × W :=
fun {W : Type} [Group W] (p : ℕ × W) (r : ℕ) ↦ (p.1 * r, p.2 ^ r)
```

<a id="def-rotlinks-isreps"></a>
**`ROTLINKS.IsReps`** (line 1239). `R` holds exactly one element of each cycle of `π`.

```lean
def ROTLINKS.IsReps : {n : ℕ} → Equiv.Perm (Fin n) → Finset (Fin n) → Prop :=
fun {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset (Fin n)) ↦ ∀ (c : Fin n), ∃! a : Fin n, a ∈ R ∧ π.SameCycle a c
```

<a id="def-rotlinks-links"></a>
**`ROTLINKS.LINKS`** (line 1242). 

```lean
def ROTLINKS.LINKS : Prop :=
∀ (Q : F18.CoxFactor) (H : Set (ℕ × Q.G)),
  ∀ A ∈ ROTCM.orbitS (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi '' H),
    A.card ≤ Module.finrank ℂ ↥(ROTHOM.EC Q.chi H) ∧
      ∃ (n : ℕ),
        ROTLINKS.CMR (F1.link (ROTCM.orbitS (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi '' H)) A)
          (Module.finrank ℂ ↥(ROTHOM.EC Q.chi H) - A.card) n
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.CMR`](VERIFY-DEFINITIONS-3.md#def-rotlinks-cmr), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`ROTCM.orbitS`](VERIFY-DEFINITIONS.md#def-rotcm-orbits), [`ROTHOM.EC`](VERIFY-DEFINITIONS.md#def-rothom-ec).

<a id="def-rotlinks-splits"></a>
**`ROTLINKS.SPLITS`** (line 1246). for each face `t` of `P(W)` the stabiliser is a product `∏ P_c` as in `LinkSplit`; if `T = R^j ∘ u` keeps `t`, then `u` permutes the `P_c`, by a permutation `π` that has a set `R` with one element of each cycle.

```lean
def ROTLINKS.SPLITS : Prop :=
∀ (Q : F18.CoxFactor),
  ∀ t ∈ F16.cpf Q.cs Q.chi,
    ∃ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q t pres Φ ∧
        ∀ (j : ℕ) (u : Q.G),
          Finset.image (ROTCM.rowT Q.chi (j, u)) t = t →
            ∃ (π : Equiv.Perm (Fin pres.r)),
              ROTLINKS.IsCompPerm Q pres u π ∧ ∃ (R : Finset (Fin pres.r)), ROTLINKS.IsReps π R
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.IsCompPerm`](VERIFY-DEFINITIONS-3.md#def-rotlinks-iscompperm), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-rotlinks-product"></a>
**`ROTLINKS.PRODUCT`** (line 1253). 

```lean
def ROTLINKS.PRODUCT : Prop :=
∀ (Q : F18.CoxFactor) (j : ℕ) (u : Q.G),
  ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u)),
    ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
        ∀ (π : Equiv.Perm (Fin pres.r)),
          ROTLINKS.IsCompPerm Q pres u π →
            ∃ (n : Fin pres.r → ℕ),
              (∀ (c : Fin pres.r),
                  ROTLINKS.CMR
                    (F16.orbitC (ROTLINKS.lkPart Q (A.biUnion F16.AtomOf.val) pres c)
                      (ROTCM.rowT Q.chi (j, u))^[Function.minimalPeriod (⇑π) c])
                    (ROTLINKS.sC Q pres c (ROTLINKS.powP (j, u) (Function.minimalPeriod (⇑π) c))) (n c)) ∧
                ∀ (R : Finset (Fin pres.r)),
                  ROTLINKS.IsReps π R →
                    A.card + ∑ c ∈ R, ROTLINKS.sC Q pres c (ROTLINKS.powP (j, u) (Function.minimalPeriod (⇑π) c)) =
                        Module.finrank ℂ ↥(ROTHOM.linC Q.chi (j, u) - 1).ker ∧
                      ROTLINKS.CMR (F1.link (F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))) A)
                        (Module.finrank ℂ ↥(ROTHOM.linC Q.chi (j, u) - 1).ker - A.card) (∏ c ∈ R, n c)
```

Uses: [`ROTLINKS.sC`](VERIFY-DEFINITIONS-3.md#def-rotlinks-sc), [`ROTHOM.linC`](VERIFY-DEFINITIONS.md#def-rothom-linc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.CMR`](VERIFY-DEFINITIONS-3.md#def-rotlinks-cmr), [`ROTLINKS.IsCompPerm`](VERIFY-DEFINITIONS-3.md#def-rotlinks-iscompperm), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTLINKS.powP`](VERIFY-DEFINITIONS-3.md#def-rotlinks-powp), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`ROTLINKS.lkPart`](VERIFY-DEFINITIONS-3.md#def-rotlinks-lkpart), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link).

<a id="def-rotlinks-isrowat"></a>
**`ROTLINKS.IsRowAt`** (line 1263). the return map of `T = R^j ∘ u` on the part over `c` is a map `R_c^k ∘ w` of `P(Q_c)`, where `Q_c` is the component.

```lean
def ROTLINKS.IsRowAt : (Q : F18.CoxFactor) →
  (pres : F18.ParaPres Q.B Q.G) →
    (F18.PVtx pres → F16.CPFVtx Q.B) → (F16.CPFVtx Q.B → F16.CPFVtx Q.B) → Fin pres.r → Prop :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B)
    (T : F16.CPFVtx Q.B → F16.CPFVtx Q.B) (c : Fin pres.r) ↦
  ∃ (k : ℕ) (w : (pres.Q c).G),
    ∀ v ∈ F16.verts (F16.cpf (pres.Q c).cs (pres.Q c).chi),
      T (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, ROTCM.rowT (pres.Q c).chi (k, w) v⟩)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-rotlinks-format"></a>
**`ROTLINKS.FormAt`** (line 1268). the formula of the link statement for one face `A`: `m + ∑ s_c = s`, and the link is Cohen-Macaulay of dimension `s - m - 1` with top rank `∏ (h_c + 1)^(s_c)`.

```lean
def ROTLINKS.FormAt : (Q : F18.CoxFactor) →
  ℕ →
    Q.G →
      Finset (F16.AtomOf (F16.CPFVtx Q.B)) →
        (pres : F18.ParaPres Q.B Q.G) → Equiv.Perm (Fin pres.r) → Finset (Fin pres.r) → Prop :=
fun (Q : F18.CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (F16.AtomOf (F16.CPFVtx Q.B))) (pres : F18.ParaPres Q.B Q.G)
    (π : Equiv.Perm (Fin pres.r)) (R : Finset (Fin pres.r)) ↦
  A.card + ∑ c ∈ R, ROTLINKS.sC Q pres c (ROTLINKS.powP (j, u) (Function.minimalPeriod (⇑π) c)) =
      Module.finrank ℂ ↥(ROTHOM.linC Q.chi (j, u) - 1).ker ∧
    ROTLINKS.CMR (F1.link (F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u))) A)
      (Module.finrank ℂ ↥(ROTHOM.linC Q.chi (j, u) - 1).ker - A.card)
      (∏ c ∈ R,
        ((pres.Q c).chi.order + 1) ^ ROTLINKS.sC Q pres c (ROTLINKS.powP (j, u) (Function.minimalPeriod (⇑π) c)))
```

Uses: [`ROTLINKS.sC`](VERIFY-DEFINITIONS-3.md#def-rotlinks-sc), [`ROTHOM.linC`](VERIFY-DEFINITIONS.md#def-rothom-linc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.CMR`](VERIFY-DEFINITIONS-3.md#def-rotlinks-cmr), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTLINKS.powP`](VERIFY-DEFINITIONS-3.md#def-rotlinks-powp), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rotlinks-rowform"></a>
**`ROTLINKS.ROWFORM`** (line 1274). 

```lean
def ROTLINKS.ROWFORM : Prop :=
∀ (Q : F18.CoxFactor) (j : ℕ) (u : Q.G),
  ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u)),
    ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
        ∀ (π : Equiv.Perm (Fin pres.r)),
          ROTLINKS.IsCompPerm Q pres u π →
            ∀ (R : Finset (Fin pres.r)),
              ROTLINKS.IsReps π R →
                (∀ c ∈ R,
                    ROTLINKS.sC Q pres c (ROTLINKS.powP (j, u) (Function.minimalPeriod (⇑π) c)) = 0 ∨
                      ROTLINKS.IsRowAt Q pres Φ (ROTCM.rowT Q.chi (j, u))^[Function.minimalPeriod (⇑π) c] c) →
                  ROTLINKS.FormAt Q j u A pres π R
```

Uses: [`ROTLINKS.sC`](VERIFY-DEFINITIONS-3.md#def-rotlinks-sc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.IsCompPerm`](VERIFY-DEFINITIONS-3.md#def-rotlinks-iscompperm), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTLINKS.powP`](VERIFY-DEFINITIONS-3.md#def-rotlinks-powp), [`ROTLINKS.FormAt`](VERIFY-DEFINITIONS-3.md#def-rotlinks-format), [`ROTLINKS.IsRowAt`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isrowat).

<a id="def-rotlinks-periodform"></a>
**`ROTLINKS.PERIODFORM`** (line 1280). `j = 0` is the case of a map `T = u ∈ W`.

```lean
def ROTLINKS.PERIODFORM : Prop :=
∀ (Q : F18.CoxFactor) (j : ℕ) (u : Q.G),
  ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, u)),
    ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
        ∀ (π : Equiv.Perm (Fin pres.r)),
          ROTLINKS.IsCompPerm Q pres u π →
            ∀ (R : Finset (Fin pres.r)),
              ROTLINKS.IsReps π R →
                (∀ c ∈ R, Q.chi.order + 2 ∣ j * Function.minimalPeriod (⇑π) c) → ROTLINKS.FormAt Q j u A pres π R
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`ROTLINKS.IsReps`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isreps), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.IsCompPerm`](VERIFY-DEFINITIONS-3.md#def-rotlinks-iscompperm), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`ROTLINKS.FormAt`](VERIFY-DEFINITIONS-3.md#def-rotlinks-format), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rotlinks-wform"></a>
**`ROTLINKS.WFORM`** (line 1286). the product is over all components.

```lean
def ROTLINKS.WFORM : Prop :=
∀ (Q : F18.CoxFactor) (u : Q.G),
  ∀ A ∈ F16.orbitC (F16.cpf Q.cs Q.chi) (F16.act Q.cs u),
    ∀ (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
      ROTLINKS.LinkSplit Q (A.biUnion F16.AtomOf.val) pres Φ →
        A.card + ∑ c : Fin pres.r, ROTLINKS.sC Q pres c (0, u) = Module.finrank ℂ ↥(ROTHOM.linC Q.chi (0, u) - 1).ker ∧
          ROTLINKS.CMR (F1.link (F16.orbitC (F16.cpf Q.cs Q.chi) (F16.act Q.cs u)) A)
            (Module.finrank ℂ ↥(ROTHOM.linC Q.chi (0, u) - 1).ker - A.card)
            (∏ c : Fin pres.r, ((pres.Q c).chi.order + 1) ^ ROTLINKS.sC Q pres c (0, u))
```

Uses: [`ROTLINKS.sC`](VERIFY-DEFINITIONS-3.md#def-rotlinks-sc), [`ROTHOM.linC`](VERIFY-DEFINITIONS.md#def-rothom-linc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTHOM.VC`](VERIFY-DEFINITIONS.md#def-rothom-vc), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTLINKS.CMR`](VERIFY-DEFINITIONS-3.md#def-rotlinks-cmr), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.link`](VERIFY-DEFINITIONS.md#def-f1-link), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-rotlinks-isextrowat"></a>
**`ROTLINKS.IsExtRowAt`** (line 1301). `R_c^k ∘ w ∘ δ` with a diagram automorphism `δ` of `Q_c` that keeps the colours.

```lean
def ROTLINKS.IsExtRowAt : (Q : F18.CoxFactor) →
  (pres : F18.ParaPres Q.B Q.G) →
    (F18.PVtx pres → F16.CPFVtx Q.B) → (F16.CPFVtx Q.B → F16.CPFVtx Q.B) → Fin pres.r → Prop :=
fun (Q : F18.CoxFactor) (pres : F18.ParaPres Q.B Q.G) (Φ : F18.PVtx pres → F16.CPFVtx Q.B)
    (T : F16.CPFVtx Q.B → F16.CPFVtx Q.B) (c : Fin pres.r) ↦
  ∃ (k : ℕ) (w : (pres.Q c).G) (δ : Equiv.Perm (pres.Q c).B),
    F18.IsColDiag (pres.Q c) δ ∧
      ∀ v ∈ F16.verts (F16.cpf (pres.Q c).cs (pres.Q c).chi),
        T (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, ROTCM.rowT (pres.Q c).chi (k, w) (F18.dact δ v)⟩)
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.IsColDiag`](VERIFY-DEFINITIONS-2.md#def-f18-iscoldiag), [`F18.dact`](VERIFY-DEFINITIONS-2.md#def-f18-dact), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-rotlinks-returns"></a>
**`ROTLINKS.RETURNS`** (line 1306). first half of the open input: a map `T = R^j ∘ u` that keeps `t`, with `u` normalising `P_c`, acts on the part over `c` as an extended rotation.

```lean
def ROTLINKS.RETURNS : Prop :=
∀ (Q : F18.CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (F16.CPFVtx Q.B)) (pres : F18.ParaPres Q.B Q.G)
  (Φ : F18.PVtx pres → F16.CPFVtx Q.B),
  ROTLINKS.LinkSplit Q t pres Φ →
    Finset.image (ROTCM.rowT Q.chi (j, u)) t = t →
      ∀ (c : Fin pres.r),
        (∀ (g : (pres.Q c).G), ∃ (g' : (pres.Q c).G), u * (pres.iota c) g * u⁻¹ = (pres.iota c) g') →
          ROTLINKS.IsExtRowAt Q pres Φ (ROTCM.rowT Q.chi (j, u)) c
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F18.ParaPres`](VERIFY-DEFINITIONS-2.md#def-f18-parapres), [`F18.PVtx`](VERIFY-DEFINITIONS-2.md#def-f18-pvtx), [`ROTLINKS.IsExtRowAt`](VERIFY-DEFINITIONS-3.md#def-rotlinks-isextrowat), [`ROTLINKS.LinkSplit`](VERIFY-DEFINITIONS-3.md#def-rotlinks-linksplit), [`ROTCM.rowT`](VERIFY-DEFINITIONS.md#def-rotcm-rowt), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder).

## File `Library/Steps/Sec9x.lean`

<a id="def-sec9x-ps"></a>
**`SEC9X.ps`** (line 21). The angle `ψ = π/h`.

```lean
def SEC9X.ps : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  Real.pi / ↑χ.order
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sec9x-ez"></a>
**`SEC9X.ez`** (line 25). `exp(ia) v` in `V ⊕ iV`, for `v ∈ V`.

```lean
def SEC9X.ez : {B : Type} → ℝ → (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (a : ℝ) (v : B →₀ ℝ) ↦ (Real.cos a • v, Real.sin a • v)
```

<a id="def-sec9x-iseig"></a>
**`SEC9X.IsEig`** (line 45). `ρ` is a positive eigenvector of `Γ`: `Σ_j Γ_ij ρ_j = 2 cos(π/h) ρ_i`.

```lean
def SEC9X.IsEig : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (v : B → ℝ) ↦
  (∀ (i : B), 0 < v i) ∧ ∀ (i : B), ∑ j : B, FANPLACE.Gm M i j * v j = 2 * Real.cos (SEC9X.ps χ) * v i
```

Uses: [`SEC9X.ps`](VERIFY-DEFINITIONS-3.md#def-sec9x-ps), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Gm`](VERIFY-DEFINITIONS.md#def-fanplace-gm).

<a id="def-sec9x-isarm"></a>
**`SEC9X.IsArm`** (line 126). An arm of length `m ≥ 1`: different nodes `e_1, …, e_(m+1)` such that for `1 ≤ k ≤ m` the edge `{e_k, e_(k+1)}` has the label 3 and `e_k` has no neighbours except `e_(k+1)` and, for `k ≥ 2`, `e_(k-1)`.

```lean
def SEC9X.IsArm : {B : Type} → CoxeterMatrix B → (ℕ → B) → ℕ → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (e : ℕ → B) (m : ℕ) ↦
  1 ≤ m ∧
    (∀ (k l : ℕ), 1 ≤ k → k ≤ m + 1 → 1 ≤ l → l ≤ m + 1 → e k = e l → k = l) ∧
      ∀ (k : ℕ),
        1 ≤ k →
          k ≤ m →
            M.M (e k) (e (k + 1)) = 3 ∧ ∀ (j : B), j ≠ e k → M.M (e k) j ≠ 2 → j = e (k + 1) ∨ 2 ≤ k ∧ j = e (k - 1)
```

<a id="def-sec9x-isparts"></a>
**`SEC9X.IsParts`** (line 171). The number `r` and the part `N` of the diagram (the other part is `N' = Nᶜ`).

```lean
def SEC9X.IsParts : {B : Type} → [DecidableEq B] → CoxeterMatrix B → ℕ → Set B → Prop :=
fun {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (r : ℕ) (N : Set B) ↦
  (∃ (p : B) (q : B),
      p ∈ N ∧
        q ∉ N ∧
          3 < M.M p q ∧
            FANPLACE.Gm M p q ^ 2 = ↑r ∧
              (SimpleGraph.induce N (F16.coxeterGraph M)).Connected ∧
                (SimpleGraph.induce Nᶜ (F16.coxeterGraph M)).Connected ∧
                  ∀ i ∈ N, ∀ j ∉ N, M.M i j ≠ 2 → i = p ∧ j = q) ∨
    (∀ (i j : B), M.M i j ≤ 3) ∧ r = 2 ∧ N = Set.univ
```

Uses: [`FANPLACE.Gm`](VERIFY-DEFINITIONS.md#def-fanplace-gm), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

## File `Library/Steps/Sg2.lean`

<a id="def-sg2-rj"></a>
**`SG2.rJ`** (line 16). `r_J(w)`, the closed formula of Section 14:

```lean
def SG2.rJ : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) ↦ RHOP.twoR Q F w / 2
```

Uses: [`RHOP.twoR`](VERIFY-DEFINITIONS-3.md#def-rhop-twor), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

## File `Library/Steps/Sg3n.lean`

<a id="def-sg3n-rj"></a>
**`SG3N.rJ`** (line 20). `r_J(w)`, the closed formula of Section 14:

```lean
def SG3N.rJ : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℤ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) ↦ RHOP.twoR Q F w / 2
```

Uses: [`RHOP.twoR`](VERIFY-DEFINITIONS-3.md#def-rhop-twor), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-sg3n-nf"></a>
**`SG3N.NF`** (line 23). 

```lean
def SG3N.NF : (Q : F18.CoxFactor) → F16.Refl → Q.G → ℚ :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (w : Q.G) ↦ LTJ.sg (SG3N.rJ Q F w - 1) * ↑(LCTRE.rchi (F16.Kfw Q.cs Q.chi F w))
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`LTJ.sg`](VERIFY-DEFINITIONS-3.md#def-ltj-sg), [`SG3N.rJ`](VERIFY-DEFINITIONS-3.md#def-sg3n-rj), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`LCTRE.rchi`](VERIFY-DEFINITIONS.md#def-lctre-rchi), [`F16.Kfw`](VERIFY-DEFINITIONS.md#def-f16-kfw), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

## File `Library/Steps/Signclk.lean`

<a id="def-signclk-vbr"></a>
**`SIGNCLK.vbr`** (line 11). The bracket of a clock `m` that starts at the time `s` and has the length `j`: `[0] = 0`, `[1] = 1`, `[j+2] = m (s+j+1) [j+1] - [j]`.

```lean
def SIGNCLK.vbr : (ℤ → ℝ) → ℤ → ℕ → ℝ :=
fun (m : ℤ → ℝ) (s : ℤ) (x : ℕ) ↦ Nat.brecOn x (SIGNCLK.vbr._f m s)
```

<a id="def-signclk-p"></a>
**`SIGNCLK.p`** (line 18). The function `p(s,t)`, `s ≤ t`, of the clock `m`: `p(s,s) = 0`, `p(s,s+1) = 1`, `p(s,t+1) = m_t p(s,t) - p(s,t-1)` (see `p_rec`).

```lean
def SIGNCLK.p : (ℤ → ℝ) → ℤ → ℤ → ℝ :=
fun (m : ℤ → ℝ) (s t : ℤ) ↦ SIGNCLK.vbr m s (t - s).toNat
```

Uses: [`SIGNCLK.vbr`](VERIFY-DEFINITIONS-3.md#def-signclk-vbr).

## File `Library/Steps/Signextmaps.lean`

<a id="def-sgx-cl"></a>
**`SGX.cL`** (line 1961). the antilinear map `z ↦ exp(iφ) g conj(z)` of `V ⊗ ℂ = V × V`.

```lean
def SGX.cL : {B : Type} → ((B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) → ℝ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) (φ : ℝ) ↦ ROTCM.rotL B φ ∘ₗ (↑g).prodMap (-↑g)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl).

<a id="def-sgx-typ"></a>
**`SGX.Typ`** (line 2919). `g = u δ`: `u` in the group, `δ` a diagram automorphism that keeps the colours (`e = false`) or exchanges them (`e = true`).

```lean
def SGX.Typ : (Q : F18.CoxFactor) → ((Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ) → Bool → Prop :=
fun (Q : F18.CoxFactor) (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] Q.B →₀ ℝ) (e : Bool) ↦
  ∃ (u : Q.G) (δ : Equiv.Perm Q.B),
    (∀ (i j : Q.B), Q.M.M (δ i) (δ j) = Q.M.M i j) ∧
      (∀ (i : Q.B), Q.chi.colour (δ i) = (Q.chi.colour i ^^ e)) ∧
        ∀ (i : Q.B), g (F16.simpleRoot i) = ((F16.CoxeterSystem.geometricRepresentation Q.cs) u) (F16.simpleRoot (δ i))
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-sgx-tl"></a>
**`SGX.tL`** (line 3350). the real linear map `z ↦ exp(iφ) g z` (`c = false`) or `z ↦ exp(iφ) g conj(z)` (`c = true`) of `V ⊗ ℂ = V × V`.

```lean
def SGX.tL : {B : Type} → Bool → ((B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) → ℝ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (c : Bool) (g : (B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) (φ : ℝ) ↦ ROTCM.rotL B φ ∘ₗ (↑g).prodMap (bif c then -↑g else ↑g)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl).

<a id="def-sgx-ei"></a>
**`SGX.Ei`** (line 3645). the inclusion of the space `V_i` of the component `i` in `V`.

```lean
def SGX.Ei : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} →
        {χ : F16.Bicolouring cs} →
          (D : L85Cyc.Blocks cs χ) → (i : (a : D.A) × D.J a) → ((D.Q i.fst).B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (D : L85Cyc.Blocks cs χ) (i : (a : D.A) × D.J a) ↦
  Finsupp.lmapDomain ℝ ℝ (D.e i.fst i.snd)
```

Uses: [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-sgx-rayd"></a>
**`SGX.rayD`** (line 3648). the ray in `V ⊗ ℂ` of the vertex `v` of the component `i` on the copy `b`.

```lean
def SGX.rayD : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} →
        {χ : F16.Bicolouring cs} →
          (D : L85Cyc.Blocks cs χ) →
            ((a : D.A) → ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))) →
              Bool → (i : (a : D.A) × D.J a) → F16.CPFVtx (D.Q i.fst).B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (D : L85Cyc.Blocks cs χ) (k : (a : D.A) → ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))) (b : Bool)
    (i : (a : D.A) × D.J a) (v : F16.CPFVtx (D.Q i.fst).B) ↦
  ((SGX.Ei D i).prodMap (SGX.Ei D i)) (F74.xiRay (D.Q i.fst).chi (k i.fst) { half := b, vtx := v })
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`SGX.Ei`](VERIFY-DEFINITIONS-3.md#def-sgx-ei), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sgx-gtyp"></a>
**`SGX.GTyp`** (line 3652). `g = u δ`; the diagram automorphism `δ` maps the component `i` to the component `π i` and keeps its colours (`e i = false`) or exchanges them (`e i = true`).

```lean
def SGX.GTyp : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} →
        {χ : F16.Bicolouring cs} →
          (D : L85Cyc.Blocks cs χ) →
            ((B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) → Equiv.Perm ((a : D.A) × D.J a) → ((a : D.A) × D.J a → Bool) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    (D : L85Cyc.Blocks cs χ) (g : (B →₀ ℝ) ≃ₗ[ℝ] B →₀ ℝ) (π : Equiv.Perm ((a : D.A) × D.J a))
    (e : (a : D.A) × D.J a → Bool) ↦
  ∃ (u : W) (δ : Equiv.Perm B),
    (∀ (s t : B), M.M (δ s) (δ t) = M.M s t) ∧
      (∀ (s : B), g (F16.simpleRoot s) = ((F16.CoxeterSystem.geometricRepresentation cs) u) (F16.simpleRoot (δ s))) ∧
        ∀ (i : (a : D.A) × D.J a) (x : (D.Q i.fst).B),
          (∃ (x' : (D.Q (π i).fst).B), δ (D.e i.fst i.snd x) = D.e (π i).fst (π i).snd x') ∧
            χ.colour (δ (D.e i.fst i.snd x)) = (χ.colour (D.e i.fst i.snd x) ^^ e i)
```

Uses: [`L85Cyc.Blocks`](VERIFY-DEFINITIONS-2.md#def-l85cyc-blocks), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-sgx-cntc"></a>
**`SGX.cntc`** (line 4039). the number of the vertices of a face of the orbit complex that lie on the copy `b`.

```lean
def SGX.cntc : {B : Type} → Bool → Finset (F16.AtomOf (F74.XiVtx B)) → ℕ :=
fun {B : Type} (b : Bool) (T : Finset (F16.AtomOf (F74.XiVtx B))) ↦ {A ∈ T | ∀ v ∈ A.val, v.half = b}.card
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx).

## File `Library/Steps/Sxflat.lean`

<a id="def-sxflat-cpfon"></a>
**`SXFLAT.cpfOn`** (line 21). `CPF(W)_Y`: the faces of `CPF(W)` with all points in the subspace `Y`.

```lean
def SXFLAT.cpfOn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Finset (Finset (F16.CPFVtx B)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {s ∈ F16.cpf cs χ | ∀ v ∈ s, v.pt ∈ Y}
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-sxflat-kon"></a>
**`SXFLAT.KOn`** (line 25). The orbit complex of `F w`, `F ∈ {S, SR}`, on `CPF(W)_Y`;.

```lean
def SXFLAT.KOn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → F16.Refl → W → Submodule ℝ (B →₀ ℝ) → Finset (Finset (F16.AtomOf (F16.CPFVtx B))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (F : F16.Refl) (w : W) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  F16.orbitC (SXFLAT.cpfOn cs χ Y) (F16.Tmap χ F w)
```

Uses: [`F16.Tmap`](VERIFY-DEFINITIONS.md#def-f16-tmap), [`SXFLAT.cpfOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-cpfon), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-sxflat-xion"></a>
**`SXFLAT.XiOn`** (line 30). The cones of the doubled fan `Ξ(W)` with all rays in `Y + iY`.

```lean
def SXFLAT.XiOn : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Submodule ℝ (B →₀ ℝ) → Finset (Finset (F74.XiVtx B)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {c ∈ F74.Xi cs χ ω k | ∀ v ∈ c, (F74.xiRay χ k v).1 ∈ Y ∧ (F74.xiRay χ k v).2 ∈ Y}
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sxflat-fanon"></a>
**`SXFLAT.fanOn`** (line 35). The fixed fan of `z ↦ w conj(z)` in `Y + iY`: the orbit complex of the vertex map `xiT χ w` (`S w` on the first copy, `SR w` on the second) on `XiOn`.

```lean
def SXFLAT.fanOn : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                  W → Submodule ℝ (B →₀ ℝ) → Finset (Finset (F16.AtomOf (F74.XiVtx B))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W)
    (Y : Submodule ℝ (B →₀ ℝ)) ↦
  F16.orbitC (SXFLAT.XiOn cs χ ω k Y) (F74.xiT χ w)
```

Uses: [`F74.XiVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f74-xivtx-linearorder), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SXFLAT.XiOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-xion), [`F16.orbitC`](VERIFY-DEFINITIONS.md#def-f16-orbitc), [`F74.xiT`](VERIFY-DEFINITIONS-2.md#def-f74-xit), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sxflat-firstcount"></a>
**`SXFLAT.firstCount`** (line 40). The number of rays of a cone of the fixed fan that lie in the first copy.

```lean
def SXFLAT.firstCount : {B : Type} → Finset (F16.AtomOf (F74.XiVtx B)) → ℕ :=
fun {B : Type} (c : Finset (F16.AtomOf (F74.XiVtx B))) ↦ {a ∈ c | ∀ v ∈ a.val, v.half = false}.card
```

Uses: [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx).

<a id="def-sxflat-cmflat"></a>
**`SXFLAT.CMFlat`** (line 45). on every flat `Y` (the common zeros of a set `A` of roots) with `w Y ⊆ Y`, the orbit complex of `F w` on `CPF(W)_Y` is Cohen-Macaulay over `ℤ`.

```lean
def SXFLAT.CMFlat : F16.Refl → Prop :=
fun (F : F16.Refl) ↦
  ∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
    (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs),
        ∀ A ⊆ F16.roots cs,
          ∀ (w : W),
            (∀ v ∈ R3EVEN.flat M A, ((F16.CoxeterSystem.geometricRepresentation cs) w) v ∈ R3EVEN.flat M A) →
              F1.IsCM (SXFLAT.KOn cs χ F w (R3EVEN.flat M A))
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`SXFLAT.KOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-kon), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-sxflat-countflat"></a>
**`SXFLAT.CountFlat`** (line 51). for the same data all maximal cones of the fixed fan of `z ↦ w conj(z)` in `Y + iY` have the same number of rays in the first copy.

```lean
def SXFLAT.CountFlat : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs),
      ∀ A ⊆ F16.roots cs,
        ∀ (w : W),
          (∀ v ∈ R3EVEN.flat M A, ((F16.CoxeterSystem.geometricRepresentation cs) w) v ∈ R3EVEN.flat M A) →
            ∀ (ω : B → B →₀ ℝ),
              F74.IsFundamentalWeights M ω →
                ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                  F74.IsDecoration cs χ k →
                    ∃ (r : ℕ), ∀ c ∈ F1.facets (SXFLAT.fanOn cs χ ω k w (R3EVEN.flat M A)), SXFLAT.firstCount c = r
```

Uses: [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`SXFLAT.fanOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-fanon), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`SXFLAT.firstCount`](VERIFY-DEFINITIONS-3.md#def-sxflat-firstcount), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sxflat-witness"></a>
**`SXFLAT.WITNESS`** (line 58). `b` is the colour of the middle node; `F₁ = S` if the middle node is black (`b = true`), `F₁ = SR` if it is white; `F₂` is the other reflection.

```lean
def SXFLAT.WITNESS : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : F16.Bicolouring cs),
  have Y := R3EVEN.flat (CoxeterMatrix.A 3) {F16.simpleRoot 0};
  have F₁ := if χ.colour 1 = true then F16.Refl.S else F16.Refl.SR;
  have F₂ := if χ.colour 1 = true then F16.Refl.SR else F16.Refl.S;
  (∃ (a : F16.AtomOf (F16.CPFVtx (Fin 3))) (b : F16.AtomOf (F16.CPFVtx (Fin 3))) (c : F16.AtomOf (F16.CPFVtx (Fin 3)))
      (d : F16.AtomOf (F16.CPFVtx (Fin 3))),
      [a, b, c, d].Nodup ∧ SXFLAT.KOn cs χ F₁ 1 Y = {∅, {a}, {b}, {c}, {d}, {a, b}, {c, d}}) ∧
    ¬F1.IsCM (SXFLAT.KOn cs χ F₁ 1 Y) ∧
      (∃ (a : F16.AtomOf (F16.CPFVtx (Fin 3))) (b : F16.AtomOf (F16.CPFVtx (Fin 3))),
          a ≠ b ∧ SXFLAT.KOn cs χ F₂ 1 Y = {∅, {a}, {b}}) ∧
        (χ.colour 1 = true →
          ∀ (ω : Fin 3 → Fin 3 →₀ ℝ),
            F74.IsFundamentalWeights (CoxeterMatrix.A 3) ω →
              ∀ (k : (Fin 3 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
                F74.IsDecoration cs χ k →
                  (∃ c ∈ F1.facets (SXFLAT.fanOn cs χ ω k 1 Y), SXFLAT.firstCount c = 2) ∧
                    ∃ c ∈ F1.facets (SXFLAT.fanOn cs χ ω k 1 Y), SXFLAT.firstCount c ≤ 1)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`SXFLAT.fanOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-fanon), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`SXFLAT.KOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-kon), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl), [`SXFLAT.firstCount`](VERIFY-DEFINITIONS-3.md#def-sxflat-firstcount), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sxflat-witness2"></a>
**`SXFLAT.WITNESS2`** (line 73). The least witness of part 2: `A₂`, `w = 1`, `Y` the line orthogonal to a simple root, both colourings: one maximal cone has one ray in the first copy, another has none.

```lean
def SXFLAT.WITNESS2 : Prop :=
∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W) (χ : F16.Bicolouring cs)
  (ω : Fin 2 → Fin 2 →₀ ℝ),
  F74.IsFundamentalWeights (CoxeterMatrix.A 2) ω →
    ∀ (k : (Fin 2 →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      F74.IsDecoration cs χ k →
        (∃ c ∈ F1.facets (SXFLAT.fanOn cs χ ω k 1 (R3EVEN.flat (CoxeterMatrix.A 2) {F16.simpleRoot 0})),
            SXFLAT.firstCount c = 1) ∧
          ∃ c ∈ F1.facets (SXFLAT.fanOn cs χ ω k 1 (R3EVEN.flat (CoxeterMatrix.A 2) {F16.simpleRoot 0})),
            SXFLAT.firstCount c = 0
```

Uses: [`SXFLAT.fanOn`](VERIFY-DEFINITIONS-3.md#def-sxflat-fanon), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`SXFLAT.firstCount`](VERIFY-DEFINITIONS-3.md#def-sxflat-firstcount), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.flat`](VERIFY-DEFINITIONS-3.md#def-r3even-flat), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`F1.facets`](VERIFY-DEFINITIONS.md#def-f1-facets), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-sxflat-u3"></a>
**`SXFLAT.u3`** (line 561). 

```lean
def SXFLAT.u3 : Fin 4 → Fin 3 →₀ ℝ :=
fun (j : Fin 4) ↦
  Finsupp.equivFunOnFinite.symm
    (![![3 / 4, 1 / 2, 1 / 4], ![-1 / 4, 1 / 2, 1 / 4], ![-1 / 4, -1 / 2, 1 / 4], ![-1 / 4, -1 / 2, -3 / 4]] j)
```

## File `Library/Steps/Sympoly.lean`

<a id="def-sympoly-isproperface"></a>
**`SYMPOLY.IsProperFace`** (line 17). `G` is a proper face of the convex set `P`: `G ≠ P`, and for some linear function `l` and some number `a` with `l ≤ a` on `P`, `G` is the set of the points of `P` with `l = a`.

```lean
def SYMPOLY.IsProperFace : {X : Type} → [inst : AddCommGroup X] → [_root_.Module ℝ X] → Set X → Set X → Prop :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] (P G : Set X) ↦
  G ≠ P ∧ ∃ (l : X →ₗ[ℝ] ℝ) (a : ℝ), (∀ p ∈ P, l p ≤ a) ∧ G = {p : X | p ∈ P ∧ l p = a}
```

<a id="def-sympoly-isboundaryiso"></a>
**`SYMPOLY.IsBoundaryIso`** (line 22). `φ` is an isomorphism from the simplicial complex `Φ` onto the boundary complex of the convex polytope `P`, and `P` has the dimension of the space `X`: `P` is the convex hull of the points `φ v`, `v` a vertex of `Φ`; it spans `X` affinely; `φ` is a bijection from the vertices of `Φ` onto the vertices (extreme points) of `P`; and a set `c` of vertices of `Φ` is a face of `Φ` if and only if the convex hull of `φ(c)` is a proper face of `P`.

```lean
def SYMPOLY.IsBoundaryIso : {X : Type} →
  [inst : AddCommGroup X] →
    [_root_.Module ℝ X] → {ι : Type} → [LinearOrder ι] → Finset (Finset ι) → (ι → X) → Set X → Prop :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] {ι : Type} [LinearOrder ι] (Φ : Finset (Finset ι)) (φ : ι → X)
    (P : Set X) ↦
  P = (convexHull ℝ) (φ '' ↑(F16.verts Φ)) ∧
    affineSpan ℝ P = ⊤ ∧
      Set.InjOn φ ↑(F16.verts Φ) ∧
        Set.extremePoints ℝ P = φ '' ↑(F16.verts Φ) ∧
          ∀ c ⊆ F16.verts Φ, c ∈ Φ ↔ SYMPOLY.IsProperFace P ((convexHull ℝ) (φ '' ↑c))
```

Uses: [`SYMPOLY.IsProperFace`](VERIFY-DEFINITIONS-3.md#def-sympoly-isproperface), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-sympoly-bary"></a>
**`SYMPOLY.bary`** (line 29). The barycentre of the points `φ v`, `v` a vertex of `Φ`.

```lean
def SYMPOLY.bary : {X : Type} →
  [inst : AddCommGroup X] → [_root_.Module ℝ X] → {ι : Type} → [LinearOrder ι] → Finset (Finset ι) → (ι → X) → X :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] {ι : Type} [LinearOrder ι] (Φ : Finset (Finset ι)) (φ : ι → X) ↦
  (↑(F16.verts Φ).card)⁻¹ • ∑ v ∈ F16.verts Φ, φ v
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-sympoly-coneover"></a>
**`SYMPOLY.coneOver`** (line 32). The cone over the set `G` with the apex `b`, moved so that the apex is the origin: the vectors `t (p - b)` with `t ≥ 0` and `p ∈ G`, and the vector `0`.

```lean
def SYMPOLY.coneOver : {X : Type} → [inst : AddCommGroup X] → [_root_.Module ℝ X] → X → Set X → Set X :=
fun {X : Type} [AddCommGroup X] [_root_.Module ℝ X] (b : X) (G : Set X) ↦
  {x : X | x = 0 ∨ ∃ (t : ℝ), 0 ≤ t ∧ ∃ p ∈ G, x = t • (p - b)}
```

<a id="def-sympoly-actsas"></a>
**`SYMPOLY.ActsAs`** (line 37). The map `A` of `X` acts on the points `φ v`, `v` a vertex of the doubled cluster complex, as the map `L` of `V ⊕ iV` acts on the rays: if the ray vector of `v'` is the image under `L` of the ray vector of `v`, then `A (φ v) = φ v'`.

```lean
def SYMPOLY.ActsAs : {B W X : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) →
              (B → B →₀ ℝ) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) →
                  (F74.XiVtx B → X) → ((B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) → (X → X) → Prop :=
fun {B W X : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (φ : F74.XiVtx B → X)
    (L : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) (A : X → X) ↦
  ∀ (v v' : F74.XiVtx B),
    {v} ∈ F74.Xi cs χ ω k → {v'} ∈ F74.Xi cs χ ω k → F74.xiRay χ k v' = L (F74.xiRay χ k v) → A (φ v) = φ v'
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.Xi`](VERIFY-DEFINITIONS.md#def-f74-xi), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Twlev.lean`

<a id="def-twlev-dm"></a>
**`TWLEV.dM`** (line 166). the diagram automorphism on the point vertices of `CPF^(m)(W)`: `(a^k, p) ↦ ((δ a)^k, δ p)`, `δ` acting on `V` by `α_i ↦ α_(δ i)`.

```lean
def TWLEV.dM : {B : Type} → Equiv.Perm B → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B : Type} (δ : Equiv.Perm B) (v : FUSS.FussVtx B) ↦
  { root := Finsupp.mapDomain (⇑δ) v.root, colour := v.colour, pt := Finsupp.mapDomain (⇑δ) v.pt }
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-twlev-keeps"></a>
**`TWLEV.Keeps`** (line 171). `δ` keeps the Coxeter matrix and the colours.

```lean
def TWLEV.Keeps : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Equiv.Perm B → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (δ : Equiv.Perm B) ↦
  (∀ (i i' : B), M.M (δ i) (δ i') = M.M i i') ∧ ∀ (i : B), χ.colour (δ i) = χ.colour i
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-twlev-twp"></a>
**`TWLEV.twP`** (line 175). the vertex map `R^k ∘ w ∘ δ` (first `δ`) of a triple `p = (k, w, δ)`.

```lean
def TWLEV.twP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ × W × Equiv.Perm B → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℕ × W × Equiv.Perm B) (v : FUSS.FussVtx B) ↦
  FUSSRAY.rotT χ m (p.1, p.2.1) (TWLEV.dM p.2.2 v)
```

Uses: [`TWLEV.dM`](VERIFY-DEFINITIONS-3.md#def-twlev-dm), [`FUSSRAY.rotT`](VERIFY-DEFINITIONS-2.md#def-fussray-rott), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-twlev-eigp"></a>
**`TWLEV.EigP`** (line 179). the eigenspace `{ x ∈ V_ℂ : w δ x = exp(2πi k/(mh + 2)) x }` of a triple `p = (k, w, δ)`.

```lean
def TWLEV.EigP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → ℕ → ℕ × W × Equiv.Perm B → Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℕ × W × Equiv.Perm B) ↦
  Module.End.eigenspace
    (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2.1 ∘ₗ Finsupp.lmapDomain ℝ ℝ ⇑p.2.2))
    (Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 / (↑m * ↑χ.order + 2)))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Twrot.lean`

<a id="def-twrot-mult"></a>
**`TWROT.mult`** (line 3103). `s(k, w, δ)`: the complex dimension of the space `{ x ∈ V_ℂ : w δ x = exp(2 π i k/(h + 2)) x }`.

```lean
def TWROT.mult : (Q : F18.CoxFactor) → Equiv.Perm Q.B → ℕ → Q.G → ℕ :=
fun (Q : F18.CoxFactor) (δ : Equiv.Perm Q.B) (k : ℕ) (w : Q.G) ↦
  Module.finrank ℂ
    ↥(Module.End.eigenspace
        (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation Q.cs) w ∘ₗ Finsupp.lmapDomain ℝ ℝ ⇑δ))
        (Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑Q.chi.order + 2))))
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

## File `Library/Steps/Vi1step.lean`

<a id="def-vi1step-parkgen"></a>
**`VI1STEP.parkGen`** (line 121). The generator `g (C; v_0, ..., v_M) = (C b⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(M-1))`, `b = c v_M c⁻¹`.

```lean
def VI1STEP.parkGen : {G : Type} → [Group G] → G → {M : ℕ} → Set G × (Fin (M + 1) → G) → Set G × (Fin (M + 1) → G) :=
fun {G : Type} [Group G] (c : G) {M : ℕ} (p : Set G × (Fin (M + 1) → G)) ↦
  have b := c * p.2 (Fin.last M) * c⁻¹;
  ({g : G | ∃ t ∈ p.1, g = t * b⁻¹}, fun (i : Fin (M + 1)) ↦
    if ↑i = 0 then b * p.2 0 * b⁻¹ else if ↑i = 1 then b else p.2 ⟨↑i - 1, ⋯⟩)
```

## File `Library/Steps/Viii10a.lean`

<a id="def-viii10a-ttd"></a>
**`VIII10A.TTD`** (line 24). The cone `𝒯_D` of the `φ` in `𝒯` with support in the cluster `D` with the list `d`.

```lean
def VIII10A.TTD : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Set (VIII10A.Lbl cs → ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (d : B → B →₀ ℝ) ↦
  {φ : VIII10A.Lbl cs → ℝ | φ ∈ VIII10A.TT χ ∧ ∀ (b : VIII10A.Lbl cs), φ b ≠ 0 → ∃ (j : B), d j = ↑b}
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII10A.TT`](VERIFY-DEFINITIONS.md#def-viii10a-tt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.Lbl`](VERIFY-DEFINITIONS.md#def-viii10a-lbl).

<a id="def-viii10a-lifts"></a>
**`VIII10A.lifts`** (line 36). The numbers of the lifts of the label `v` with a time in the open interval from `s` to `t`.

```lean
def VIII10A.lifts : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ → ℤ → Set ℤ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (v : B →₀ ℝ) (s t : ℤ) ↦
  {n : ℤ | s < FANCHAR.time χ v n ∧ FANCHAR.time χ v n < t}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time).

<a id="def-viii10a-opensum"></a>
**`VIII10A.openSum`** (line 39). `∑ m_e f_e` over the lifts `e` of the labels of `E` (the labels of the list `c` with an index different from `k`) with a time in the open interval from `s` to `t`.

```lean
def VIII10A.openSum : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → (B → B →₀ ℝ) → B → (B → ℝ) → ((B →₀ ℝ) → B →₀ ℝ) → ℤ → ℤ → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c : B → B →₀ ℝ) (k : B) (m : B → ℝ) (f : (B →₀ ℝ) → B →₀ ℝ) (s t : ℤ) ↦
  ∑ e ∈ Finset.univ.erase k, m e • ∑ᶠ (n : ℤ) (_ : n ∈ VIII10A.lifts χ (c e) s t), FANCHAR.lft χ n (f (c e))
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10A.lifts`](VERIFY-DEFINITIONS-3.md#def-viii10a-lifts).

<a id="def-viii10a-isex"></a>
**`VIII10A.IsEx`** (line 44). `m_e` and `m'_e` are the numbers of the exchange equations of the flip of `c` to `c'` at the index `k`, for the lift number `p` of `x = c k` and the lift number `q` of `x' = c' k`: `l_x + l_x' = ∑ m_e l_e` over the lifts of `E` with `t_x < t_e < t_x'`, and `l_x' + l_(σx) = ∑ m'_e l_e` over those with `t_x' < t_e < t_(σx)`; the lift `σx` is the lift number `p + 1` of `x`; a number is 0 for a label without a lift in the interval (and at the index `k`, which is not an index of `E`).

```lean
def VIII10A.IsEx : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          {cs : CoxeterSystem M W} →
            F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → B → ℤ → ℤ → (B → ℝ) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (c c' : B → B →₀ ℝ) (k : B) (p q : ℤ) (m m' : B → ℝ) ↦
  m k = 0 ∧
    m' k = 0 ∧
      (∀ (e : B), e ≠ k → VIII10A.lifts χ (c e) (FANCHAR.time χ (c k) p) (FANCHAR.time χ (c' k) q) = ∅ → m e = 0) ∧
        (∀ (e : B),
            e ≠ k → VIII10A.lifts χ (c e) (FANCHAR.time χ (c' k) q) (FANCHAR.time χ (c k) (p + 1)) = ∅ → m' e = 0) ∧
          FANCHAR.lft χ p (F16.xv χ (c k)) + FANCHAR.lft χ q (F16.xv χ (c' k)) =
              VIII10A.openSum χ c k m (F16.xv χ) (FANCHAR.time χ (c k) p) (FANCHAR.time χ (c' k) q) ∧
            FANCHAR.lft χ q (F16.xv χ (c' k)) + FANCHAR.lft χ (p + 1) (F16.xv χ (c k)) =
              VIII10A.openSum χ c k m' (F16.xv χ) (FANCHAR.time χ (c' k) q) (FANCHAR.time χ (c k) (p + 1))
```

Uses: [`VIII10A.openSum`](VERIFY-DEFINITIONS-3.md#def-viii10a-opensum), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv), [`VIII10A.lifts`](VERIFY-DEFINITIONS-3.md#def-viii10a-lifts).

## File `Library/Steps/Viii10b.lean`

<a id="def-viii10b-wt"></a>
**`VIII10B.wt`** (line 17). The vector `l` of weight type of the lift number `n` of the label `v`: `(-γ)^n (1 - γ)⁻¹ v`.

```lean
def VIII10B.wt : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (n : ℤ)
    (v : B →₀ ℝ) ↦
  FANCHAR.lft χ n (F16.xv χ v)
```

Uses: [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.xv`](VERIFY-DEFINITIONS.md#def-f16-xv).

<a id="def-viii10b-isexch"></a>
**`VIII10B.IsExch`** (line 20). The equations of a flip.

```lean
def VIII10B.IsExch : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → B → ℤ → ℤ → (B → ℝ) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (k : B) (p q : ℤ) (m m' : B → ℝ) ↦
  m k = 0 ∧
    m' k = 0 ∧
      ∃ (n : B → ℤ) (n' : B → ℤ),
        (∀ (e : B),
            m e ≠ 0 →
              FANCHAR.time χ (a k) p < FANCHAR.time χ (a e) (n e) ∧
                FANCHAR.time χ (a e) (n e) < FANCHAR.time χ (a' k) q) ∧
          (∀ (e : B),
              m' e ≠ 0 →
                FANCHAR.time χ (a' k) q < FANCHAR.time χ (a e) (n' e) ∧
                  FANCHAR.time χ (a e) (n' e) < FANCHAR.time χ (a k) (p + 1)) ∧
            VIII10B.wt χ p (a k) + VIII10B.wt χ q (a' k) = ∑ e : B, m e • VIII10B.wt χ (n e) (a e) ∧
              VIII10B.wt χ q (a' k) + VIII10B.wt χ (p + 1) (a k) = ∑ e : B, m' e • VIII10B.wt χ (n' e) (a e)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`VIII10B.wt`](VERIFY-DEFINITIONS-3.md#def-viii10b-wt).

<a id="def-viii10b-islifts"></a>
**`VIII10B.IsLifts`** (line 30). The choice of lifts with `t_x < t_x' < t_x + h + 2`.

```lean
def VIII10B.IsLifts : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B →₀ ℝ) → B → ℤ → ℤ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a a' : B → B →₀ ℝ) (k : B) (p q : ℤ) ↦
  FANCHAR.time χ (a k) p < FANCHAR.time χ (a' k) q ∧ FANCHAR.time χ (a' k) q < FANCHAR.time χ (a k) p + (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii10b-isexmat"></a>
**`VIII10B.IsExMat`** (line 34). `X` is the exchange matrix `B^C` of the cluster `C` with the list `a`: `B_xx = 0`, and `B_xe = m'_e - m_e` for the numbers of the flip of `C` at the label `x`.

```lean
def VIII10B.IsExMat : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Matrix B B ℝ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) (X : Matrix B B ℝ) ↦
  ∀ (k : B),
    X k k = 0 ∧
      ∀ (a' : B → B →₀ ℝ) (p q : ℤ) (m m' : B → ℝ),
        CLJUMP.IsFlipAt χ a a' k →
          VIII10B.IsLifts χ a a' k p q → VIII10B.IsExch χ a a' k p q m m' → ∀ (e : B), e ≠ k → X k e = m' e - m e
```

Uses: [`CLJUMP.IsFlipAt`](VERIFY-DEFINITIONS.md#def-cljump-isflipat), [`VIII10B.IsExch`](VERIFY-DEFINITIONS-3.md#def-viii10b-isexch), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10B.IsLifts`](VERIFY-DEFINITIONS-3.md#def-viii10b-islifts).

<a id="def-viii10b-tt"></a>
**`VIII10B.TT`** (line 38). The space `𝒯`: the functions `φ ≥ 0` on the set of labels (the almost positive roots) whose support consists of pairwise compatible labels.

```lean
def VIII10B.TT : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  { φ : ↥(F16.aPos cs) → ℝ //
    (∀ (b : ↥(F16.aPos cs)), 0 ≤ φ b) ∧ ∀ (b b' : ↥(F16.aPos cs)), φ b ≠ 0 → φ b' ≠ 0 → b ≠ b' → F16.Compat χ ↑b ↑b' }
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat).

<a id="def-viii10b-insttopologicalspacett"></a>
**`VIII10B.instTopologicalSpaceTT`** (line 42). `𝒯` has the topology of a subspace of the space of all functions on the labels.

```lean
@[instance_reducible] def VIII10B.instTopologicalSpaceTT : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → TopologicalSpace (VIII10B.TT χ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  { IsOpen := VIII10B.instTopologicalSpaceTT._aux_1 χ, isOpen_univ := ⋯, isOpen_inter := ⋯, isOpen_sUnion := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10B.TT`](VERIFY-DEFINITIONS-3.md#def-viii10b-tt).

<a id="def-viii10b-gab"></a>
**`VIII10B.Gab`** (line 45). The number `G_ab` for the label with the index `i` in the list `a` of a cluster and the label `b`.

```lean
def VIII10B.Gab : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → B → ↥(F16.aPos cs) → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) (i : B) (b : ↥(F16.aPos cs)) ↦
  CLSTAB.col cs χ a (↑b) i
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`CLSTAB.col`](VERIFY-DEFINITIONS.md#def-clstab-col), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii10b-qc"></a>
**`VIII10B.qC`** (line 48). The tropical coordinates `q_C(φ)_a = ∑_b G_ab φ(b)`.

```lean
def VIII10B.qC : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → VIII10B.TT χ → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) (φ : VIII10B.TT χ) (i : B) ↦
  ∑ b : ↥(F16.aPos cs), VIII10B.Gab χ a i b * ↑φ b
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII10B.TT`](VERIFY-DEFINITIONS-3.md#def-viii10b-tt), [`VIII10B.Gab`](VERIFY-DEFINITIONS-3.md#def-viii10b-gab), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat).

<a id="def-viii10b-oo"></a>
**`VIII10B.OO`** (line 51). The list of the cluster `O` of the negative simple roots, with the nodes as index set.

```lean
def VIII10B.OO : (B : Type) → B → B →₀ ℝ :=
fun (B : Type) (i : B) ↦ -F16.simpleRoot i
```

Uses: [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/Steps/Viii10c.lean`

<a id="def-viii10c-catstab-hn"></a>
**`VIII10C.CatStab.HN`** (line 20). `HN P E l`: the object `E` has a filtration `0 = E_0 → E_1 → ... → E_n = E` by distinguished triangles `E_{j-1} → E_j → A_j → E_{j-1}[1]` with non-zero `A_j` in `P φ_j` and `φ_1 > ... > φ_n`; `l` is the list of the pairs `(φ_j, A_j)`.

```lean
inductive VIII10C.CatStab.HN.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [CategoryTheory.Pretriangulated C] → (ℝ → C → Prop) → C → List (ℝ × C) → Prop
number of parameters: 8
constructors:
VIII10C.CatStab.HN.nil : ∀ {C : Type u} [inst : CategoryTheory.Category.{v, u} C]
  [inst_1 : CategoryTheory.Limits.HasZeroObject C] [inst_2 : CategoryTheory.HasShift C ℤ]
  [inst_3 : CategoryTheory.Preadditive C] [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
  [inst_5 : CategoryTheory.Pretriangulated C] {P : ℝ → C → Prop} {E : C},
  CategoryTheory.Limits.IsZero E → VIII10C.CatStab.HN P E []
VIII10C.CatStab.HN.snoc : ∀ {C : Type u} [inst : CategoryTheory.Category.{v, u} C]
  [inst_1 : CategoryTheory.Limits.HasZeroObject C] [inst_2 : CategoryTheory.HasShift C ℤ]
  [inst_3 : CategoryTheory.Preadditive C] [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
  [inst_5 : CategoryTheory.Pretriangulated C] {P : ℝ → C → Prop} {E' E A : C} {l : List (ℝ × C)} {φ : ℝ} (f : E' ⟶ E)
  (g : E ⟶ A) (h : A ⟶ E'⟦1⟧),
  VIII10C.CatStab.HN P E' l →
    CategoryTheory.Pretriangulated.Triangle.mk f g h ∈ CategoryTheory.Pretriangulated.distinguishedTriangles →
      P φ A → ¬CategoryTheory.Limits.IsZero A → (∀ p ∈ l, φ < p.1) → VIII10C.CatStab.HN P E (l ++ [(φ, A)])
```

<a id="def-viii10c-catstab-cond"></a>
**`VIII10C.CatStab.Cond`** (line 27). A stability condition `(Z, P)` (Bridgeland, "Stability conditions on triangulated categories", Definition 5.1), with the support property: `Z` is additive on the distinguished triangles, that is a homomorphism from the Grothendieck group; `P φ` is the full additive subcategory of the semistable objects of phase `φ`.

```lean
structure VIII10C.CatStab.Cond.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
  [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] : Type u
number of parameters: 7
fields:
  VIII10C.CatStab.Cond.Z : C → ℂ
  VIII10C.CatStab.Cond.P : ℝ → C → Prop
  VIII10C.CatStab.Cond.add : ∀ T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles,
      self.Z T.obj₂ = self.Z T.obj₁ + self.Z T.obj₃
  VIII10C.CatStab.Cond.iso : ∀ {φ : ℝ} {E F : C}, self.P φ E → ∀ (a : E ≅ F), self.P φ F
  VIII10C.CatStab.Cond.zero : ∀ {φ : ℝ} {E : C}, CategoryTheory.Limits.IsZero E → self.P φ E
  VIII10C.CatStab.Cond.sum : ∀ {φ : ℝ} {E F : C}, self.P φ E → self.P φ F → self.P φ (E ⊞ F)
  VIII10C.CatStab.Cond.charge : ∀ {φ : ℝ} {E : C},
      self.P φ E →
        ¬CategoryTheory.Limits.IsZero E → ∃ (m : ℝ), 0 < m ∧ self.Z E = ↑m * Complex.exp (↑Real.pi * ↑φ * Complex.I)
  VIII10C.CatStab.Cond.shift : ∀ {φ : ℝ} {E : C}, self.P (φ + 1) (E⟦1⟧) ↔ self.P φ E
  VIII10C.CatStab.Cond.hom : ∀ {φ ψ : ℝ} {E F : C}, ψ < φ → self.P φ E → self.P ψ F → ∀ (f : E ⟶ F), f = 0
  VIII10C.CatStab.Cond.hn : ∀ (E : C), ∃ (l : List (ℝ × C)), VIII10C.CatStab.HN self.P E l
  VIII10C.CatStab.Cond.supp : ∀ (f : C → ℝ),
      (∀ T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles, f T.obj₂ = f T.obj₁ + f T.obj₃) →
        ∃ (K : ℝ), ∀ (φ : ℝ) (E : C), self.P φ E → |f E| ≤ K * ‖self.Z E‖
constructor:
  VIII10C.CatStab.Cond.mk.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] (Z : C → ℂ) (P : ℝ → C → Prop)
    (add : ∀ T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles, Z T.obj₂ = Z T.obj₁ + Z T.obj₃)
    (iso : ∀ {φ : ℝ} {E F : C}, P φ E → ∀ (a : E ≅ F), P φ F)
    (zero : ∀ {φ : ℝ} {E : C}, CategoryTheory.Limits.IsZero E → P φ E)
    (sum : ∀ {φ : ℝ} {E F : C}, P φ E → P φ F → P φ (E ⊞ F))
    (charge :
      ∀ {φ : ℝ} {E : C},
        P φ E → ¬CategoryTheory.Limits.IsZero E → ∃ (m : ℝ), 0 < m ∧ Z E = ↑m * Complex.exp (↑Real.pi * ↑φ * Complex.I))
    (shift : ∀ {φ : ℝ} {E : C}, P (φ + 1) (E⟦1⟧) ↔ P φ E)
    (hom : ∀ {φ ψ : ℝ} {E F : C}, ψ < φ → P φ E → P ψ F → ∀ (f : E ⟶ F), f = 0)
    (hn : ∀ (E : C), ∃ (l : List (ℝ × C)), VIII10C.CatStab.HN P E l)
    (supp :
      ∀ (f : C → ℝ),
        (∀ T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles, f T.obj₂ = f T.obj₁ + f T.obj₃) →
          ∃ (K : ℝ), ∀ (φ : ℝ) (E : C), P φ E → |f E| ≤ K * ‖Z E‖) :
    VIII10C.CatStab.Cond C
```

Uses: [`VIII10C.CatStab.HN`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-hn).

<a id="def-viii10c-catstab-top"></a>
**`VIII10C.CatStab.top`** (line 47). the largest phase `φ⁺` of a filtration.

```lean
def VIII10C.CatStab.top.{u} : {C : Type u} → List (ℝ × C) → ℝ :=
fun {C : Type u} (l : List (ℝ × C)) ↦ (Option.map Prod.fst l.head?).getD 0
```

<a id="def-viii10c-catstab-bot"></a>
**`VIII10C.CatStab.bot`** (line 50). the smallest phase `φ⁻` of a filtration.

```lean
def VIII10C.CatStab.bot.{u} : {C : Type u} → List (ℝ × C) → ℝ :=
fun {C : Type u} (l : List (ℝ × C)) ↦ (Option.map Prod.fst l.getLast?).getD 0
```

<a id="def-viii10c-catstab-mass"></a>
**`VIII10C.CatStab.mass`** (line 53). the mass: the sum of `|Z|` over the semistable factors.

```lean
def VIII10C.CatStab.mass.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [inst_5 : CategoryTheory.Pretriangulated C] → VIII10C.CatStab.Cond C → List (ℝ × C) → ℝ :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] (σ : VIII10C.CatStab.Cond C) (l : List (ℝ × C)) ↦
  (List.map (fun (p : ℝ × C) ↦ ‖σ.Z p.2‖) l).sum
```

Uses: [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond).

<a id="def-viii10c-catstab-dst"></a>
**`VIII10C.CatStab.dst`** (line 56). Bridgeland's generalized metric on the stability conditions (Proposition 8.1 of the same paper): the supremum over the non-zero objects of `|φ⁺ - φ'⁺|`, `|φ⁻ - φ'⁻|` and `|log (m/m')|`.

```lean
def VIII10C.CatStab.dst.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [inst_5 : CategoryTheory.Pretriangulated C] → VIII10C.CatStab.Cond C → VIII10C.CatStab.Cond C → ENNReal :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] (σ τ : VIII10C.CatStab.Cond C) ↦
  ⨆ (E : C),
    ⨆ (_ : ¬CategoryTheory.Limits.IsZero E),
      ⨆ (l : List (ℝ × C)),
        ⨆ (l' : List (ℝ × C)),
          ⨆ (_ : VIII10C.CatStab.HN σ.P E l),
            ⨆ (_ : VIII10C.CatStab.HN τ.P E l'),
              ENNReal.ofReal
                (max
                  (max |VIII10C.CatStab.top l - VIII10C.CatStab.top l'|
                    |VIII10C.CatStab.bot l - VIII10C.CatStab.bot l'|)
                  |Real.log (VIII10C.CatStab.mass σ l / VIII10C.CatStab.mass τ l')|)
```

Uses: [`VIII10C.CatStab.bot`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-bot), [`VIII10C.CatStab.HN`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-hn), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond), [`VIII10C.CatStab.top`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-top), [`VIII10C.CatStab.mass`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-mass).

<a id="def-viii10c-catstab-insttopologicalspacecond"></a>
**`VIII10C.CatStab.instTopologicalSpaceCond`** (line 61). The topology of the space of the stability conditions: the topology of the generalized metric.

```lean
@[instance_reducible] def VIII10C.CatStab.instTopologicalSpaceCond.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [inst_5 : CategoryTheory.Pretriangulated C] → TopologicalSpace (VIII10C.CatStab.Cond C) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] ↦
  {
    IsOpen := fun (U : Set (VIII10C.CatStab.Cond C)) ↦
      ∀ σ ∈ U, ∃ (ε : ENNReal), 0 < ε ∧ ∀ (τ : VIII10C.CatStab.Cond C), VIII10C.CatStab.dst σ τ < ε → τ ∈ U,
    isOpen_univ := ⋯, isOpen_inter := ⋯, isOpen_sUnion := ⋯ }
```

Uses: [`VIII10C.CatStab.dst`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-dst), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond).

<a id="def-viii10c-catstab-istwist"></a>
**`VIII10C.CatStab.IsTwist`** (line 75). `Φ` is the spherical twist in the object `S`: a `ℂ`-linear triangulated autoequivalence with a natural transformation from the identity such that, for each `E`, the evaluation map `⊕_n Hom(S[n], E) ⊗ S[n] → E` (written with a basis `b n` of each `Hom(S[n], E)`, a finite number of vectors in all, and the direct sum `X` with the inclusions `ι`) and `E → Φ E` are two maps of a distinguished triangle.

```lean
def VIII10C.CatStab.IsTwist.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [CategoryTheory.Pretriangulated C] → [CategoryTheory.Linear ℂ C] → C → CategoryTheory.Functor C C → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] [CategoryTheory.Linear ℂ C] (S : C) (Φ : CategoryTheory.Functor C C) ↦
  Φ.IsEquivalence ∧
    (∃ (_ : Φ.Additive), CategoryTheory.Functor.Linear ℂ Φ) ∧
      (∃ (x : Φ.CommShift ℤ), Φ.IsTriangulated) ∧
        ∃ (η : CategoryTheory.Functor.id C ⟶ Φ),
          ∀ (E : C),
            ∃ (d : ℤ → ℕ) (b : (n : ℤ) → Module.Basis (Fin (d n)) ℂ (S⟦n⟧ ⟶ E)) (X : C) (ι :
              (p : (n : ℤ) × Fin (d n)) → S⟦p.fst⟧ ⟶ X) (ev : X ⟶ E) (δ : Φ.obj E ⟶ X⟦1⟧),
              {n : ℤ | d n ≠ 0}.Finite ∧
                Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk X ι)) ∧
                  (∀ (p : (n : ℤ) × Fin (d n)), CategoryTheory.CategoryStruct.comp (ι p) ev = (b p.fst) p.snd) ∧
                    CategoryTheory.Pretriangulated.Triangle.mk ev (η.app E) δ ∈
                      CategoryTheory.Pretriangulated.distinguishedTriangles
```

<a id="def-viii10c-catstab-carries"></a>
**`VIII10C.CatStab.Carries`** (line 83). `τ` is the image of `σ` under the autoequivalence `Φ`: `τ = (Z ∘ Φ⁻¹, Φ P)`.

```lean
def VIII10C.CatStab.Carries.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [inst_5 : CategoryTheory.Pretriangulated C] →
              CategoryTheory.Functor C C → VIII10C.CatStab.Cond C → VIII10C.CatStab.Cond C → Prop :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] (Φ : CategoryTheory.Functor C C) (σ τ : VIII10C.CatStab.Cond C) ↦
  (∀ (E : C), τ.Z (Φ.obj E) = σ.Z E) ∧ ∀ (φ : ℝ) (E : C), τ.P φ (Φ.obj E) ↔ σ.P φ E
```

Uses: [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond).

<a id="def-viii10c-catstab-br"></a>
**`VIII10C.CatStab.Br`** (line 86). The group of the permutations of the space of the stability conditions that is generated by the spherical twists in the objects with the property `s`.

```lean
def VIII10C.CatStab.Br.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [inst_5 : CategoryTheory.Pretriangulated C] →
              [CategoryTheory.Linear ℂ C] → (C → Prop) → Subgroup (Equiv.Perm (VIII10C.CatStab.Cond C)) :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] [CategoryTheory.Linear ℂ C] (s : C → Prop) ↦
  Subgroup.closure
    {π : Equiv.Perm (VIII10C.CatStab.Cond C) |
      ∃ (S : C) (Φ : CategoryTheory.Functor C C),
        s S ∧ VIII10C.CatStab.IsTwist S Φ ∧ ∀ (σ : VIII10C.CatStab.Cond C), VIII10C.CatStab.Carries Φ σ (π σ)}
```

Uses: [`VIII10C.CatStab.Carries`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-carries), [`VIII10C.CatStab.IsTwist`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-istwist), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond).

<a id="def-viii10c-catstab-quo"></a>
**`VIII10C.CatStab.Quo`** (line 89). The quotient of the space of the stability conditions by the group of the spherical twists, with the quotient topology.

```lean
@[reducible] def VIII10C.CatStab.Quo.{v, u} : {C : Type u} →
  [inst : CategoryTheory.Category.{v, u} C] →
    [inst_1 : CategoryTheory.Limits.HasZeroObject C] →
      [inst_2 : CategoryTheory.HasShift C ℤ] →
        [inst_3 : CategoryTheory.Preadditive C] →
          [inst_4 : ∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] →
            [CategoryTheory.Pretriangulated C] → [CategoryTheory.Linear ℂ C] → (C → Prop) → Type u :=
fun {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
    [CategoryTheory.Pretriangulated C] [CategoryTheory.Linear ℂ C] (s : C → Prop) ↦
  MulAction.orbitRel.Quotient (↥(VIII10C.CatStab.Br s)) (VIII10C.CatStab.Cond C)
```

Uses: [`VIII10C.CatStab.Br`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-br), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond).

<a id="def-viii10c-dg-mdl"></a>
**`VIII10C.DG.Mdl`** (line 104). The right dg modules over the dg algebra `(A, d)` (as modules with the curvature 0, that is with `d ∘ d = 0`).

```lean
@[reducible] def VIII10C.DG.Mdl : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} → [inst_2 : GradedAlgebra 𝒜] → {d : A →ₗ[ℂ] A} → TauCeti.IsDGAlgebra 𝒜 d → Type 1 :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    (h : TauCeti.IsDGAlgebra 𝒜 d) ↦
  TauCeti.CurvedDGRightModuleCat ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra).

<a id="def-viii10c-dg-ho"></a>
**`VIII10C.DG.Ho`** (line 107). The homotopy category of the right dg modules.

```lean
@[reducible] def VIII10C.DG.Ho : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} → [inst_2 : GradedAlgebra 𝒜] → {d : A →ₗ[ℂ] A} → TauCeti.IsDGAlgebra 𝒜 d → Type 1 :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    (h : TauCeti.IsDGAlgebra 𝒜 d) ↦
  TauCeti.DGHomotopyCategory ℂ (VIII10C.DG.Mdl h)
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl).

<a id="def-viii10c-dg-bnd"></a>
**`VIII10C.DG.bnd`** (line 112). the space of the boundaries of a dg module, in the space of the cycles.

```lean
def VIII10C.DG.bnd : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} →
        [inst_2 : GradedAlgebra 𝒜] →
          {d : A →ₗ[ℂ] A} → {h : TauCeti.IsDGAlgebra 𝒜 d} → (M : VIII10C.DG.Mdl h) → Submodule ℂ ↥M.differential.ker :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    {h : TauCeti.IsDGAlgebra 𝒜 d} (M : VIII10C.DG.Mdl h) ↦
  Submodule.comap M.differential.ker.subtype M.differential.range
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl).

<a id="def-viii10c-dg-coh"></a>
**`VIII10C.DG.Coh`** (line 115). the total cohomology `ker d / im d` of a dg module.

```lean
@[reducible] def VIII10C.DG.Coh : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} →
        [inst_2 : GradedAlgebra 𝒜] → {d : A →ₗ[ℂ] A} → {h : TauCeti.IsDGAlgebra 𝒜 d} → VIII10C.DG.Mdl h → Type :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    {h : TauCeti.IsDGAlgebra 𝒜 d} (M : VIII10C.DG.Mdl h) ↦
  ↥M.differential.ker ⧸ VIII10C.DG.bnd M
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`VIII10C.DG.bnd`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-bnd), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl).

<a id="def-viii10c-dg-fincoh"></a>
**`VIII10C.DG.FinCoh`** (line 120). the dg modules with finite-dimensional total cohomology.

```lean
def VIII10C.DG.FinCoh : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} →
        [inst_2 : GradedAlgebra 𝒜] →
          {d : A →ₗ[ℂ] A} → (h : TauCeti.IsDGAlgebra 𝒜 d) → CategoryTheory.ObjectProperty (VIII10C.DG.Ho h) :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    (h : TauCeti.IsDGAlgebra 𝒜 d) (E : VIII10C.DG.Ho h) ↦
  Module.Finite ℂ (VIII10C.DG.Coh E.obj)
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`VIII10C.DG.bnd`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-bnd), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`VIII10C.DG.Coh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-coh), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory).

<a id="def-viii10c-dg-acyclic"></a>
**`VIII10C.DG.Acyclic`** (line 123). the acyclic dg modules.

```lean
def VIII10C.DG.Acyclic : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} →
        [inst_2 : GradedAlgebra 𝒜] →
          {d : A →ₗ[ℂ] A} → (h : TauCeti.IsDGAlgebra 𝒜 d) → CategoryTheory.ObjectProperty (VIII10C.DG.Ho h) :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    (h : TauCeti.IsDGAlgebra 𝒜 d) (E : VIII10C.DG.Ho h) ↦
  ∀ (x : E.obj.carrier), E.obj.differential x = 0 → ∃ (y : E.obj.carrier), E.obj.differential y = x
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory).

<a id="def-viii10c-dg-kproj"></a>
**`VIII10C.DG.KProj`** (line 126). the K-projective dg modules: each map to an acyclic dg module is homotopic to 0.

```lean
def VIII10C.DG.KProj : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} →
        [inst_2 : GradedAlgebra 𝒜] →
          {d : A →ₗ[ℂ] A} → (h : TauCeti.IsDGAlgebra 𝒜 d) → CategoryTheory.ObjectProperty (VIII10C.DG.Ho h) :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    (h : TauCeti.IsDGAlgebra 𝒜 d) ↦
  (VIII10C.DG.Acyclic h).leftOrthogonal
```

Uses: [`VIII10C.DG.Acyclic`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-acyclic), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl).

<a id="def-viii10c-dg-d"></a>
**`VIII10C.DG.D`** (line 129). The derived category of the dg modules with finite-dimensional total cohomology: the full subcategory of the K-projective ones in the homotopy category.

```lean
@[reducible] def VIII10C.DG.D : {A : Type} →
  [inst : Ring A] →
    [inst_1 : Algebra ℂ A] →
      {𝒜 : ℤ → Submodule ℂ A} → [inst_2 : GradedAlgebra 𝒜] → {d : A →ₗ[ℂ] A} → TauCeti.IsDGAlgebra 𝒜 d → Type 1 :=
fun {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}
    (h : TauCeti.IsDGAlgebra 𝒜 d) ↦
  (VIII10C.DG.FinCoh h ⊓ VIII10C.DG.KProj h).FullSubcategory
```

Uses: [`VIII10C.DG.KProj`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-kproj), [`VIII10C.DG.FinCoh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-fincoh), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`TauCeti.IsDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-isdgalgebra), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl).

<a id="def-viii10c-dg-dq"></a>
**`VIII10C.DG.DQ`** (line 318). The derived category `D` of the dg modules with finite-dimensional cohomology over the CY₃ Ginzburg algebra of `Q`.

```lean
@[reducible] def VIII10C.DG.DQ : (Q : Type) →
  [inst : Quiver Q] → [Fintype Q] → [(i j : Q) → Fintype (i ⟶ j)] → Type 1 :=
fun (Q : Type) [Quiver Q] [Fintype Q] [(i j : Q) → Fintype (i ⟶ j)] ↦ VIII10C.DG.D ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.ginzburgThreeDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedifferential), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby-gradedalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver), [`VIII10C.DG.D`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-d).

<a id="def-viii10c-dg-issimpleat"></a>
**`VIII10C.DG.IsSimpleAt`** (line 323). `S` is the simple object at the node `i` of the standard heart: its cohomology is one-dimensional, it lies in degree 0, and the idempotent of the node `i` acts on it as the identity.

```lean
def VIII10C.DG.IsSimpleAt : {Q : Type} →
  [inst : Quiver Q] → [inst_1 : Fintype Q] → [inst_2 : (i j : Q) → Fintype (i ⟶ j)] → Q → VIII10C.DG.DQ Q → Prop :=
fun {Q : Type} [Quiver Q] [Fintype Q] [(i j : Q) → Fintype (i ⟶ j)] (i : Q) (S : VIII10C.DG.DQ Q) ↦
  ∃ x ∈ S.obj.obj.grading 0,
    S.obj.obj.differential x = 0 ∧
      (∀ (y : S.obj.obj.carrier), S.obj.obj.differential y ≠ x) ∧
        (∀ (z : S.obj.obj.carrier),
            S.obj.obj.differential z = 0 → ∃ (c : ℂ) (y : S.obj.obj.carrier), z = c • x + S.obj.obj.differential y) ∧
          ∃ (y : S.obj.obj.carrier),
            MulOpposite.op
                  (TauCeti.PathAlgebra.vertexIdempotent ℂ
                    (have this := i;
                    this)) •
                x =
              x + S.obj.obj.differential y
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`VIII10C.DG.KProj`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-kproj), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`VIII10C.DG.FinCoh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-fincoh), [`TauCeti.ginzburgThreeDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedifferential), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.PathAlgebra.vertexIdempotent`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-vertexidempotent), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`VIII10C.DG.DQ`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-dq), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby-gradedalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

<a id="def-viii10c-dg-stabbr"></a>
**`VIII10C.DG.StabBr`** (line 333). The quotient `Stab(D)/Br(D)` by the group that is generated by the spherical twists in the simple objects of the standard heart.

```lean
@[reducible] def VIII10C.DG.StabBr : (Q : Type) →
  [inst : Quiver Q] → [Fintype Q] → [(i j : Q) → Fintype (i ⟶ j)] → Type 1 :=
fun (Q : Type) [Quiver Q] [Fintype Q] [(i j : Q) → Fintype (i ⟶ j)] ↦
  VIII10C.CatStab.Quo fun (S : VIII10C.DG.DQ Q) ↦ ∃ (i : Q), VIII10C.DG.IsSimpleAt i S
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`VIII10C.DG.KProj`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-kproj), [`TauCeti.CurvedDGRightModuleCat.homotopyPretriangulated`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homotopypretriangulated), [`VIII10C.DG.FinCoh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-fincoh), [`TauCeti.ginzburgThreeDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedifferential), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instlinear), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`VIII10C.CatStab.Quo`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-quo), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`VIII10C.DG.DQ`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-dq), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`VIII10C.DG.IsSimpleAt`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-issimpleat), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby-gradedalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

<a id="def-viii10c-tt"></a>
**`VIII10C.TT`** (line 540). The space `𝒯`:

```lean
def VIII10C.TT : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  { φ : (B →₀ ℝ) →₀ ℝ // CLSTAB.Trop cs χ φ }
```

Uses: [`CLSTAB.Trop`](VERIFY-DEFINITIONS-2.md#def-clstab-trop), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii10c-ispi"></a>
**`VIII10C.IsPi`** (line 543). `P` is the map `Π`: the point `z = g (∑ y_i ρ₁(a_i) + ∑ x_j ρ₂(r b_j))` of the cone of the doubled cluster fan with the clusters `a` (first copy), `b` (second copy) and the mark `g`, with coefficients `y, x ≥ 0`, goes to the pair `(φ, ψ)`, where `φ` has the value `x_j` at the label `b_j`, `ψ` has the value `y_i` at the label `a_i`, and all other values are 0.

```lean
def VIII10C.IsPi : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → (CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : CLCHART.VC cs → VIII10C.TT cs χ × VIII10C.TT cs χ) ↦
  ∀ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ),
    FANCHAR.Lists χ a →
      FANCHAR.Lists χ b →
        CLJUMP.IsTrans χ a b r →
          (∀ (i : B), 0 ≤ y i) →
            (∀ (j : B), 0 ≤ x j) →
              (↑(P ((CLCHART.toVC cs) ((CLSTAB.act cs g) (CLSTAB.pt cs χ k a b r y x)))).1 =
                  ∑ j : B, fun₀ | b j => x j) ∧
                ↑(P ((CLCHART.toVC cs) ((CLSTAB.act cs g) (CLSTAB.pt cs χ k a b r y x)))).2 = ∑ i : B, fun₀ | a i => y i
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY-DEFINITIONS.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY-DEFINITIONS.md#def-clchart-tovc), [`CLSTAB.Trop`](VERIFY-DEFINITIONS-2.md#def-clstab-trop), [`VIII10C.TT`](VERIFY-DEFINITIONS-3.md#def-viii10c-tt), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLSTAB.act`](VERIFY-DEFINITIONS.md#def-clstab-act), [`CLCHART.instModuleRealVC`](VERIFY-DEFINITIONS.md#def-clchart-instmodulerealvc), [`CLSTAB.pt`](VERIFY-DEFINITIONS.md#def-clstab-pt), [`CLJUMP.IsTrans`](VERIFY-DEFINITIONS.md#def-cljump-istrans), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii10c-qc"></a>
**`VIII10C.qC`** (line 550). the coordinate `q_C(φ)_i = ∑_b G_ib φ(b)`, the sum over the labels `b`, for the cluster `C` with the list `c`;.

```lean
def VIII10C.qC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ((B →₀ ℝ) →₀ ℝ) → B → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (c : B → B →₀ ℝ) (φ : (B →₀ ℝ) →₀ ℝ) (i : B) ↦
  φ.sum fun (b : B →₀ ℝ) (t : ℝ) ↦ CLSTAB.col cs χ c b i * t
```

Uses: [`CLSTAB.col`](VERIFY-DEFINITIONS.md#def-clstab-col), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii10c-belongs"></a>
**`VIII10C.Belongs`** (line 553). the exchange graph `A` belongs to `W`: the matrix at the vertex `s₀` is the matrix `B^O` of the cluster of the negative simple roots, under the bijection `e`.

```lean
def VIII10C.Belongs : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] →
      {cs : CoxeterSystem M W} → F16.Bicolouring cs → (A : CLCHART.TropAtlas) → (s₀ : A.V) → B ≃ A.I s₀ → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) ↦
  ∀ (i j : B), A.v s₀ (e i) (e j) = CLCHART.v0 χ i j
```

Uses: [`CLCHART.v0`](VERIFY-DEFINITIONS.md#def-clchart-v0), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii10c-istheta"></a>
**`VIII10C.IsTheta`** (line 556). `θ` is the map `ϑ : 𝒯 → 𝒳`: its chart at `s₀` is `q_O`, for the cluster `O` of the negative simple roots.

```lean
def VIII10C.IsTheta : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                (A : CLCHART.TropAtlas) → (s₀ : A.V) → B ≃ A.I s₀ → (VIII10C.TT cs χ → A.X) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (θ : VIII10C.TT cs χ → A.X) ↦
  ∀ (φ : VIII10C.TT cs χ) (i : B), ↑(θ φ) s₀ (e i) = VIII10C.qC cs χ (fun (i : B) ↦ -F16.simpleRoot i) (↑φ) i
```

Uses: [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`CLSTAB.Trop`](VERIFY-DEFINITIONS-2.md#def-clstab-trop), [`VIII10C.TT`](VERIFY-DEFINITIONS-3.md#def-viii10c-tt), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10C.qC`](VERIFY-DEFINITIONS-3.md#def-viii10c-qc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

<a id="def-viii10c-mir1"></a>
**`VIII10C.Mir1`** (line 560). (1) of the lemma: a reflection of `W` fixes `z`.

```lean
def VIII10C.Mir1 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (z : CLCHART.VC cs) ↦
  ∃ (t : W), cs.IsReflection t ∧ t • z = z
```

Uses: [`CLCHART.VC`](VERIFY-DEFINITIONS.md#def-clchart-vc), [`CLCHART.instMulActionVC`](VERIFY-DEFINITIONS.md#def-clchart-instmulactionvc).

<a id="def-viii10c-mir2"></a>
**`VIII10C.Mir2`** (line 563). (2) of the lemma: there are a cluster `C ⊇ supp ψ` and a label `x ∈ C ∖ supp ψ` with `q_C(φ)_x = 0`.

```lean
def VIII10C.Mir2 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ((B →₀ ℝ) →₀ ℝ) → ((B →₀ ℝ) →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (φ ψ : (B →₀ ℝ) →₀ ℝ) ↦
  ∃ (c : B → B →₀ ℝ),
    FANCHAR.Lists χ c ∧ (∀ y ∈ ψ.support, ∃ (i : B), c i = y) ∧ ∃ (x : B), c x ∉ ψ.support ∧ VIII10C.qC cs χ c φ x = 0
```

Uses: [`VIII10C.qC`](VERIFY-DEFINITIONS-3.md#def-viii10c-qc), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii10c-isorient"></a>
**`VIII10C.IsOrient`** (line 702). the underlying graph of the quiver on the nodes is the simply laced diagram of `M`: there is one arrow, in one of the two directions, between `i` and `j` if `m_ij = 3`, and no arrow in all other cases.

```lean
def VIII10C.IsOrient : {B : Type} → CoxeterMatrix B → [inst : Quiver B] → [(i j : B) → Fintype (i ⟶ j)] → Prop :=
fun {B : Type} (M : CoxeterMatrix B) [Quiver B] [(i j : B) → Fintype (i ⟶ j)] ↦
  ∀ (i j : B), Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) = if M.M i j = 3 then 1 else 0
```

<a id="def-viii10c-quivm"></a>
**`VIII10C.quivM`** (line 706). the skew matrix of the quiver: the number of the arrows `i → j` minus the number of the arrows `j → i`.

```lean
def VIII10C.quivM : (B : Type) → [inst : Quiver B] → [(i j : B) → Fintype (i ⟶ j)] → B → B → ℤ :=
fun (B : Type) [Quiver B] [(i j : B) → Fintype (i ⟶ j)] (i j : B) ↦ ↑(Fintype.card (i ⟶ j)) - ↑(Fintype.card (j ⟶ i))
```

<a id="def-viii10c-bridgelandruddat94"></a>
**`VIII10C.BridgelandRuddat94`** (line 710). for each quiver `Q` whose underlying graph is a connected simply laced Dynkin diagram, `Stab(D)/Br(D)` is homeomorphic to the cluster stability space of each exchange graph that has the matrix of `Q` at some vertex.

```lean
def VIII10C.BridgelandRuddat94 : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [Finite W]
  (x : CoxeterSystem M W),
  F16.IsIrreducible M →
    (∀ (i j : B), i ≠ j → M.M i j = 2 ∨ M.M i j = 3) →
      ∀ [inst_4 : Quiver B] [inst_5 : (i j : B) → Fintype (i ⟶ j)],
        VIII10C.IsOrient M →
          ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀),
            (∀ (i j : B), A.v s₀ (e i) (e j) = ↑(VIII10C.quivM B i j)) → Nonempty (VIII10C.DG.StabBr B ≃ₜ ↑A.S)
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`F16.IsIrreducible`](VERIFY-DEFINITIONS.md#def-f16-isirreducible), [`VIII10C.DG.KProj`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-kproj), [`TauCeti.CurvedDGRightModuleCat.homotopyPretriangulated`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homotopypretriangulated), [`VIII10C.DG.FinCoh`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-fincoh), [`TauCeti.ginzburgThreeDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedifferential), [`CLCHART.instTopologicalSpaceX`](VERIFY-DEFINITIONS.md#def-clchart-insttopologicalspacex), [`VIII10C.CatStab.Br`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-br), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`CLCHART.TropAtlas.X`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-x), [`TauCeti.DGHomotopyCategory.instLinear`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instlinear), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`CLCHART.TropAtlas`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas), [`VIII10C.DG.Ho`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-ho), [`CLCHART.TropAtlas.S`](VERIFY-DEFINITIONS.md#def-clchart-tropatlas-s), [`VIII10C.DG.DQ`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-dq), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`VIII10C.DG.IsSimpleAt`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-issimpleat), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`VIII10C.DG.StabBr`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-stabbr), [`TauCeti.PathAlgebra.gradeBy.gradedAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby-gradedalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`VIII10C.DG.Mdl`](VERIFY-DEFINITIONS-3.md#def-viii10c-dg-mdl), [`VIII10C.IsOrient`](VERIFY-DEFINITIONS-3.md#def-viii10c-isorient), [`TauCeti.PathAlgebra.gradeBy`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-gradeby), [`VIII10C.CatStab.Cond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-cond), [`TauCeti.PathAlgebra.instRingPathAlgebraOfFinite`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instringpathalgebraoffinite), [`VIII10C.CatStab.instTopologicalSpaceCond`](VERIFY-DEFINITIONS-3.md#def-viii10c-catstab-insttopologicalspacecond), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver), [`VIII10C.quivM`](VERIFY-DEFINITIONS-3.md#def-viii10c-quivm).

## File `Library/Steps/Viii11c.lean`

<a id="def-viii11c-per"></a>
**`VIII11C.per`** (line 17). `L = mh + 2`.

```lean
def VIII11C.per : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↑m * ↑χ.order + 2
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-comp"></a>
**`VIII11C.Comp`** (line 20). `C` is the set of all lifts of a set of pairwise compatible `m`-labels.

```lean
def VIII11C.Comp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) ↦
  (∀ x ∈ C, FANPLACE.Pl χ x ∧ ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ C) ∧
    ∀ x ∈ C,
      ∀ y ∈ C,
        x ≠ y →
          0 ≤ x.1 - y.1 → x.1 - y.1 ≤ VIII11C.per χ m - 1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii11c-mcl"></a>
**`VIII11C.MCl`** (line 25). `C` is the set of all lifts of an `m`-cluster.

```lean
def VIII11C.MCl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) ↦
  VIII11C.Comp χ ω st m C ∧ ∀ (C' : Set (ℤ × B)), VIII11C.Comp χ ω st m C' → C ⊆ C' → C' = C
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Comp`](VERIFY-DEFINITIONS-3.md#def-viii11c-comp).

<a id="def-viii11c-hk"></a>
**`VIII11C.hk`** (line 31). The place `x[n]`: `n` steps `x ↦ x[1] = (t + h, i*)`.

```lean
def VIII11C.hk : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (n : ℤ) (x : ℤ × B) ↦
  (x.1 + n * ↑χ.order, if Even n then x.2 else st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-cls"></a>
**`VIII11C.cls`** (line 37). The class `[x; y]` for the relation `[sh_m x; (-1)^m y] = [x; y]`.

```lean
def VIII11C.cls : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x : ℤ × B) (y : B →₀ ℝ) ↦
  {q : (ℤ × B) × (B →₀ ℝ) | ∃ (k : ℤ), q = (FUSSPL.shk χ st m k x, FUSSPL.sgv (↑m * k) y)}
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`FUSSPL.sgv`](VERIFY-DEFINITIONS.md#def-fusspl-sgv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11c-lkd"></a>
**`VIII11C.Lkd`** (line 41). The ordered pair `(v, v')` of vertices is linked (Definition 11.6).

```lean
def VIII11C.Lkd : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B →₀ ℝ) → (B → B) → ℕ → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  ∃ (x : ℤ × B) (x' : ℤ × B) (g : W),
    FANPLACE.Pl χ x ∧
      FANPLACE.Pl χ x' ∧
        0 ≤ x'.1 - x.1 ∧
          x'.1 - x.1 ≤ VIII11C.per χ m - 1 ∧
            v = VIII11C.cls χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x)) ∧
              v' = VIII11C.cls χ st m x' (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x')) ∧
                (x'.1 - x.1 ≤ ↑χ.order ∨ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω x') = 0)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.cls`](VERIFY-DEFINITIONS-3.md#def-viii11c-cls), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-fct"></a>
**`VIII11C.Fct`** (line 48). The set `[C, g]_s` of vertices.

```lean
def VIII11C.Fct : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → W → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (g : W) (s : ℤ) ↦
  {v : Set ((ℤ × B) × (B →₀ ℝ)) |
    ∃ a ∈ C,
      s ≤ a.1 ∧
        a.1 ≤ s + VIII11C.per χ m - 1 ∧
          v = VIII11C.cls χ st m a (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω a))}
```

Uses: [`VIII11C.cls`](VERIFY-DEFINITIONS-3.md#def-viii11c-cls), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii11c-lkp"></a>
**`VIII11C.LkP`** (line 52). `(A, A')` is a linked pair of facets over the `m`-clusters `C` and `D`.

```lean
def VIII11C.LkP : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B →₀ ℝ) →
              (B → B) →
                ℕ →
                  Set (ℤ × B) → Set (ℤ × B) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  VIII11C.MCl χ ω st m C ∧
    VIII11C.MCl χ ω st m D ∧
      (∃ (g : W) (s : ℤ), A = VIII11C.Fct χ ω st m C g s) ∧
        (∃ (g : W) (s : ℤ), A' = VIII11C.Fct χ ω st m D g s) ∧ ∀ v ∈ A, ∀ v' ∈ A', VIII11C.Lkd χ ω st m v v'
```

Uses: [`VIII11C.Lkd`](VERIFY-DEFINITIONS-3.md#def-viii11c-lkd), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11c-fct).

<a id="def-viii11c-rh"></a>
**`VIII11C.Rh`** (line 62). The map `ϱ`: the basis vector of the place `x` goes to `d_x`.

```lean
def VIII11C.Rh : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (ℤ × B →₀ ℝ) →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  Finsupp.linearCombination ℝ (FANPLACE.dd χ)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11c-tl"></a>
**`VIII11C.Tl`** (line 65). `w` is the vector `b~ = ∑ G_{ab} a~` of the place `b`: a combination of the lifts `a` of `C` with `0 ≤ t_b - t_a ≤ L - 1`, with `ϱ(w) = d_b`.

```lean
def VIII11C.Tl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → ℤ × B → (ℤ × B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C : Set (ℤ × B)) (b : ℤ × B) (w : ℤ × B →₀ ℝ) ↦
  w ∈ Finsupp.supported ℝ ℝ {a : ℤ × B | a ∈ C ∧ 0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ VIII11C.per χ m - 1} ∧
    (VIII11C.Rh χ) w = FANPLACE.dd χ b
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Rh`](VERIFY-DEFINITIONS-3.md#def-viii11c-rh).

<a id="def-viii11c-as"></a>
**`VIII11C.As`** (line 69). The space `A_I`, the span of the vectors `a~` with `a ∈ C` and `t_a ∈ I`.

```lean
def VIII11C.As : {B : Type} → Set (ℤ × B) → (ℤ → Prop) → Submodule ℝ (ℤ × B →₀ ℝ) :=
fun {B : Type} (C : Set (ℤ × B)) (I : ℤ → Prop) ↦ Finsupp.supported ℝ ℝ {a : ℤ × B | a ∈ C ∧ I a.1}
```

<a id="def-viii11c-bs"></a>
**`VIII11C.Bs`** (line 72). The space `B_I`, the span of the vectors `b~` with `b ∈ D` and `t_b ∈ I`.

```lean
def VIII11C.Bs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ → Prop) → Submodule ℝ (ℤ × B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (I : ℤ → Prop) ↦
  Submodule.span ℝ {w : ℤ × B →₀ ℝ | ∃ b ∈ D, I b.1 ∧ VIII11C.Tl χ m C b w}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Tl`](VERIFY-DEFINITIONS-3.md#def-viii11c-tl).

<a id="def-viii11c-cut"></a>
**`VIII11C.Cut`** (line 76). The cut space `V_s = A_{<s} ∩ B_{≥s}`.

```lean
def VIII11C.Cut : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → ℤ → Submodule ℝ (ℤ × B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (s : ℤ) ↦
  (VIII11C.As C fun (t : ℤ) ↦ t < s) ⊓ VIII11C.Bs χ m C D fun (t : ℤ) ↦ s ≤ t
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.As`](VERIFY-DEFINITIONS-3.md#def-viii11c-as), [`VIII11C.Bs`](VERIFY-DEFINITIONS-3.md#def-viii11c-bs).

<a id="def-viii11c-vv"></a>
**`VIII11C.VV`** (line 79). The cut space as a subspace of `V`.

```lean
def VIII11C.VV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → ℤ → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (s : ℤ) ↦
  Submodule.map (VIII11C.Rh χ) (VIII11C.Cut χ m C D s)
```

Uses: [`VIII11C.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11c-cut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Rh`](VERIFY-DEFINITIONS-3.md#def-viii11c-rh).

<a id="def-viii11c-prj"></a>
**`VIII11C.Prj`** (line 82). `w'` is the projection of `w` onto `V_r` along `B_{<r} ⊕ A_{≥r}`.

```lean
def VIII11C.Prj : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → ℤ → (ℤ × B →₀ ℝ) → (ℤ × B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (r : ℤ) (w w' : ℤ × B →₀ ℝ) ↦
  w' ∈ VIII11C.Cut χ m C D r ∧ w - w' ∈ (VIII11C.Bs χ m C D fun (t : ℤ) ↦ t < r) ⊔ VIII11C.As C fun (t : ℤ) ↦ r ≤ t
```

Uses: [`VIII11C.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11c-cut), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.As`](VERIFY-DEFINITIONS-3.md#def-viii11c-as), [`VIII11C.Bs`](VERIFY-DEFINITIONS-3.md#def-viii11c-bs).

<a id="def-viii11c-upm"></a>
**`VIII11C.upm`** (line 87). The operator `Up` from the time `s` to the time `s + 1`, as a map of `V`.

```lean
def VIII11C.upm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Set (ℤ × B) → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (D : Set (ℤ × B)) (s : ℤ) (v : B →₀ ℝ) ↦
  v + ∑ j : B, if (s, j) ∈ D then FANPLACE.ip M v (FANPLACE.ll χ ω (s + 2, j)) • FANPLACE.dd χ (s, j) else 0
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii11c-dnm"></a>
**`VIII11C.dnm`** (line 92). The operator `Dn` from the time `s` to the time `s - 1`, as a map of `V`.

```lean
def VIII11C.dnm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Set (ℤ × B) → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (C : Set (ℤ × B)) (s : ℤ) (v : B →₀ ℝ) ↦
  v - ∑ j : B, if (s - 1, j) ∈ C then FANPLACE.ip M v (FANPLACE.ll χ ω (s - 1, j)) • FANPLACE.dd χ (s - 1, j) else 0
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii11c-xm"></a>
**`VIII11C.Xm`** (line 96). Definition 11.10: the set `X_s`.

```lean
def VIII11C.Xm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Set (ℤ × B) → Set (ℤ × B) → ℤ → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) (s : ℤ) (x : ℤ × B) ↦
  (FANPLACE.Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + ↑χ.order - 1) ∧
    (∀ a ∈ C,
        s ≤ a.1 → a.1 ≤ s + VIII11C.per χ m - ↑χ.order - 2 → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω a) = 0) ∧
      (∀ a ∈ C,
          s - ↑χ.order - 1 ≤ a.1 → a.1 ≤ s - 1 → 0 ≤ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (a.1 + 2, a.2))) ∧
        (∀ b ∈ D,
            s + ↑χ.order + 2 ≤ b.1 →
              b.1 ≤ s + VIII11C.per χ m - 1 → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω b) = 0) ∧
          ∀ b ∈ D, s ≤ b.1 → b.1 ≤ s + ↑χ.order + 1 → 0 ≤ FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω b)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-km"></a>
**`VIII11C.Km`** (line 104). The cone `K_s` spanned by the `d_x`, `x ∈ X_s`.

```lean
def VIII11C.Km : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Set (ℤ × B) → Set (ℤ × B) → ℤ → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) (s : ℤ) (v : B →₀ ℝ) ↦
  ∃ (c : ℤ × B →₀ ℝ), (∀ (x : ℤ × B), 0 ≤ c x) ∧ (∀ x ∈ c.support, VIII11C.Xm χ ω m C D s x) ∧ v = (VIII11C.Rh χ) c
```

Uses: [`VIII11C.Xm`](VERIFY-DEFINITIONS-3.md#def-viii11c-xm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Rh`](VERIFY-DEFINITIONS-3.md#def-viii11c-rh).

<a id="def-viii11c-expw"></a>
**`VIII11C.ExpW`** (line 113). `r = ∑ c_x ρ_x φ(t_x - s + 1)` for some expression `v = ∑ c_x d_x` with `c_x ≥ 0` and `s ≤ t_x ≤ s + h - 1`.

```lean
def VIII11C.ExpW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → (ℝ → ℝ) → ℤ → (B →₀ ℝ) → ℝ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : B → ℝ) (φ : ℝ → ℝ) (s : ℤ) (v : B →₀ ℝ) (r : ℝ) ↦
  ∃ (c : ℤ × B → ℝ),
    (∀ (x : ℤ × B), 0 ≤ c x) ∧
      v = ∑ x ∈ FANWEIGHT.Win χ s, c x • FANPLACE.dd χ x ∧
        r = ∑ x ∈ FANWEIGHT.Win χ s, c x * (p x.2 * φ (↑x.1 - ↑s + 1))
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANWEIGHT.Win`](VERIFY-DEFINITIONS-2.md#def-fanweight-win), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11c-wtw"></a>
**`VIII11C.WtW`** (line 117). The weight: the smallest of these numbers.

```lean
def VIII11C.WtW : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → (ℝ → ℝ) → ℤ → (B →₀ ℝ) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (p : B → ℝ) (φ : ℝ → ℝ) (s : ℤ) (v : B →₀ ℝ) ↦
  sInf {r : ℝ | VIII11C.ExpW χ p φ s v r}
```

Uses: [`VIII11C.ExpW`](VERIFY-DEFINITIONS-3.md#def-viii11c-expw), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11c-ph1"></a>
**`VIII11C.ph1`** (line 122). the weight function `φ_1(j) = sin(jη)`.

```lean
def VIII11C.ph1 : ℝ → ℝ → ℝ :=
fun (η j : ℝ) ↦ Real.sin (j * η)
```

<a id="def-viii11c-ph2"></a>
**`VIII11C.ph2`** (line 125). the weight function `φ_2(j) = sin(jη) + q sin((j - 1)η)`.

```lean
def VIII11C.ph2 : ℝ → ℝ → ℝ → ℝ :=
fun (q η j : ℝ) ↦ Real.sin (j * η) + q * Real.sin ((j - 1) * η)
```

<a id="def-viii11c-eta"></a>
**`VIII11C.Eta`** (line 128). the condition on the angle `η`.

```lean
def VIII11C.Eta : ℕ → ℝ → ℝ → Prop :=
fun (h : ℕ) (q η : ℝ) ↦
  0 < q ∧ Real.pi / (↑h + 1) < η ∧ η < Real.pi / ↑h ∧ Real.sin ((↑h + 1) * η) + q * Real.sin (↑h * η) = 0
```

<a id="def-viii11c-btw"></a>
**`VIII11C.Btw`** (line 131). the coordinates of `v'` in frame `s` are between 0 and those of `v`.

```lean
def VIII11C.Btw : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → (B →₀ ℝ) → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (s : ℤ) (v' v : B →₀ ℝ) ↦
  ∀ (y : ℤ × B),
    FANPLACE.Pl χ y →
      y.1 = s ∨ y.1 = s + 1 →
        0 ≤ FANPLACE.ip M v' (FANPLACE.ll χ ω y) ∧
          FANPLACE.ip M v' (FANPLACE.ll χ ω y) ≤ FANPLACE.ip M v (FANPLACE.ll χ ω y)
```

Uses: [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii11c-cpl"></a>
**`VIII11C.Cpl`** (line 138). The place `b` is a complement of `N`: the set `N` and the `m`-label of `b` form an `m`-cluster.

```lean
def VIII11C.Cpl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b : ℤ × B) ↦
  FANPLACE.Pl χ b ∧ VIII11C.MCl χ ω st m (N ∪ Set.range fun (k : ℤ) ↦ FUSSPL.shk χ st m k b)
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl).

<a id="def-viii11c-rv"></a>
**`VIII11C.rv`** (line 148). The vector `ρ_1(v)` (`b = false`) or `ρ_2(v)` (`b = true`) of the vertex `v = [x; y]`: `ζ^(m t_x) y` or `ζ^(m t_x + 1) y`, `ζ = exp(πi/L)`; `p + i q` is the pair `(p, q)`.

```lean
def VIII11C.rv : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool × Set ((ℤ × B) × (B →₀ ℝ)) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : Bool × Set ((ℤ × B) × (B →₀ ℝ))) ↦
  if h : a.2.Nonempty then
    (ROTCM.rotL B (Real.pi * (↑m * ↑h.some.1.1 + if a.1 = true then 1 else 0) / (↑m * ↑χ.order + 2))) (h.some.2, 0)
  else 0
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-vs"></a>
**`VIII11C.Vs`** (line 152). The vertices of the pair `(A, A')`: those of `A` in the first copy, those of `A'` in the second copy.

```lean
def VIII11C.Vs : {α : Type} → Set α → Set α → Set (Bool × α) :=
fun {α : Type} (A A' : Set α) ↦ {a : Bool × α | a.1 = false ∧ a.2 ∈ A ∨ a.1 = true ∧ a.2 ∈ A'}
```

<a id="def-viii11c-cn"></a>
**`VIII11C.Cn`** (line 155). The cone that the vectors of the vertices in `S` span; `τ(A, A')` is the cone of `Vs A A'`.

```lean
def VIII11C.Cn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Set (Bool × Set ((ℤ × B) × (B →₀ ℝ))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (S : Set (Bool × Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (l : Bool × Set ((ℤ × B) × (B →₀ ℝ)) →₀ ℝ),
      (∀ (a : Bool × Set ((ℤ × B) × (B →₀ ℝ))), 0 ≤ l a) ∧
        (∀ a ∈ l.support, a ∈ S) ∧ z = l.sum fun (a : Bool × Set ((ℤ × B) × (B →₀ ℝ))) (c : ℝ) ↦ c • VIII11C.rv χ m a}
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.rv`](VERIFY-DEFINITIONS-3.md#def-viii11c-rv).

<a id="def-viii11c-zw"></a>
**`VIII11C.zw`** (line 164). The vector `ζ^(ε_i) ω_i`, `ε_i = 1` for `ε i = true` and `ε_i = -1` for `ε i = false`; the printed `ω_i` is `(1/2) • ω i`.

```lean
def VIII11C.zw : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B → B →₀ ℝ) → (B → Bool) → B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (ω : B → B →₀ ℝ) (ε : B → Bool) (i : B) ↦
  (ROTCM.rotL B ((if ε i = true then 1 else -1) * (Real.pi / (↑m * ↑χ.order + 2)))) ((1 / 2) • ω i, 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-sgn"></a>
**`VIII11C.Sgn`** (line 168). The `2n` vectors of the pair `(A, A')` are the `ω_i` and the `ζ^(ε_i) ω_i`.

```lean
def VIII11C.Sgn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ → (B → B →₀ ℝ) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → (B → Bool) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (ω : B → B →₀ ℝ) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (ε : B → Bool) ↦
  (VIII11C.Vs A A').ncard = 2 * Fintype.card B ∧
    Set.InjOn (VIII11C.rv χ m) (VIII11C.Vs A A') ∧
      VIII11C.rv χ m '' VIII11C.Vs A A' = (Set.range fun (i : B) ↦ ((1 / 2) • ω i, 0)) ∪ Set.range (VIII11C.zw χ m ω ε)
```

Uses: [`VIII11C.zw`](VERIFY-DEFINITIONS-3.md#def-viii11c-zw), [`VIII11C.Vs`](VERIFY-DEFINITIONS-3.md#def-viii11c-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.rv`](VERIFY-DEFINITIONS-3.md#def-viii11c-rv).

<a id="def-viii11c-pieces"></a>
**`VIII11C.PIECES`** (line 178). Lemma 11.9. `v = ∑ c_j d_{x_j}`, `c_j ≥ 0`, `s ≤ t_{x_j} ≤ s + h - 1`; `(Z, e)` is the canonical decomposition of `v` in the window of frame `s`; `y` is any place.

```lean
def VIII11C.PIECES : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) ↦
  ∀ (s : ℤ) (ι : Type) (J : Finset ι) (c : ι → ℝ) (x : ι → ℤ × B) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) (y : ℤ × B),
    (∀ j ∈ J, 0 ≤ c j) →
      (∀ j ∈ J, FANPLACE.Pl χ (x j) ∧ s ≤ (x j).1 ∧ (x j).1 ≤ s + ↑χ.order - 1) →
        FANCONE.Can χ ω s (∑ j ∈ J, c j • FANPLACE.dd χ (x j)) Z e →
          FANPLACE.Pl χ y →
            ((∀ j ∈ J, FANPLACE.ip M (FANPLACE.dd χ (x j)) (FANPLACE.ll χ ω y) ≤ 0) →
                ∀ z ∈ Z, FANPLACE.ip M (FANPLACE.dd χ z) (FANPLACE.ll χ ω y) ≤ 0) ∧
              ((∀ j ∈ J, 0 ≤ FANPLACE.ip M (FANPLACE.dd χ (x j)) (FANPLACE.ll χ ω y)) →
                  ∀ z ∈ Z, 0 ≤ FANPLACE.ip M (FANPLACE.dd χ z) (FANPLACE.ll χ ω y)) ∧
                ((∀ j ∈ J, FANPLACE.ip M (FANPLACE.dd χ (x j)) (FANPLACE.ll χ ω y) = 0) →
                  ∀ z ∈ Z, FANPLACE.ip M (FANPLACE.dd χ z) (FANPLACE.ll χ ω y) = 0)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCONE.Can`](VERIFY-DEFINITIONS-2.md#def-fancone-can), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-cuts"></a>
**`VIII11C.CUTS`** (line 186). The setting of 11.11 to 11.15 for the clusters `C`, `D` of a linked pair: each lift `b` of `D` has exactly one vector `b~`; `ϱ` is injective on `V_s`; the projections of `V_s` onto `V_{s+1}` and `V_{s-1}` exist, are unique, and are the maps `upm` and `dnm` on `ϱ(V_s)`.

```lean
def VIII11C.CUTS : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) ↦
  (∀ b ∈ D, ∃! w : ℤ × B →₀ ℝ, VIII11C.Tl χ m C b w) ∧
    ∀ (s : ℤ),
      Set.InjOn ⇑(VIII11C.Rh χ) ↑(VIII11C.Cut χ m C D s) ∧
        ∀ w ∈ VIII11C.Cut χ m C D s,
          (∃! u : ℤ × B →₀ ℝ, VIII11C.Prj χ m C D (s + 1) w u) ∧
            (∀ (u : ℤ × B →₀ ℝ),
                VIII11C.Prj χ m C D (s + 1) w u → (VIII11C.Rh χ) u = VIII11C.upm χ ω D s ((VIII11C.Rh χ) w)) ∧
              (∃! u : ℤ × B →₀ ℝ, VIII11C.Prj χ m C D (s - 1) w u) ∧
                ∀ (u : ℤ × B →₀ ℝ),
                  VIII11C.Prj χ m C D (s - 1) w u → (VIII11C.Rh χ) u = VIII11C.dnm χ ω C s ((VIII11C.Rh χ) w)
```

Uses: [`VIII11C.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11c-cut), [`VIII11C.Prj`](VERIFY-DEFINITIONS-3.md#def-viii11c-prj), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Tl`](VERIFY-DEFINITIONS-3.md#def-viii11c-tl), [`VIII11C.upm`](VERIFY-DEFINITIONS-3.md#def-viii11c-upm), [`VIII11C.dnm`](VERIFY-DEFINITIONS-3.md#def-viii11c-dnm), [`VIII11C.Rh`](VERIFY-DEFINITIONS-3.md#def-viii11c-rh).

<a id="def-viii11c-mx"></a>
**`VIII11C.MX`** (line 194). Lemma 11.11 (1), (2), (3).

```lean
def VIII11C.MX : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) ↦
  ∀ (s : ℤ) (x : ℤ × B),
    VIII11C.Xm χ ω m C D s x →
      ((∀ a ∈ C, a.1 = s - ↑χ.order - 1 → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω (a.1 + 2, a.2)) = 0) ∧
          ∀ b ∈ D,
            b.1 = s + ↑χ.order ∨ b.1 = s + ↑χ.order + 1 → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω b) = 0) ∧
        FANPLACE.dd χ x ∈ VIII11C.VV χ m C D s ∧
          (x.1 = s → x ∈ D ∧ VIII11C.upm χ ω D s (FANPLACE.dd χ x) = 0) ∧
            (x.1 = s + ↑χ.order - 1 → VIII11C.hk cs χ st (-1) x ∈ C ∧ VIII11C.dnm χ ω C s (FANPLACE.dd χ x) = 0)
```

Uses: [`VIII11C.Xm`](VERIFY-DEFINITIONS-3.md#def-viii11c-xm), [`VIII11C.hk`](VERIFY-DEFINITIONS-3.md#def-viii11c-hk), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.upm`](VERIFY-DEFINITIONS-3.md#def-viii11c-upm), [`VIII11C.VV`](VERIFY-DEFINITIONS-3.md#def-viii11c-vv), [`VIII11C.dnm`](VERIFY-DEFINITIONS-3.md#def-viii11c-dnm), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mcones"></a>
**`VIII11C.MCONES`** (line 202). Proposition 11.12 (1), (2) and the last claim.

```lean
def VIII11C.MCONES : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) ↦
  (∀ (s : ℤ) (v : B →₀ ℝ), ∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), FANCONE.Can χ ω s v Z e) ∧
    (∀ (s : ℤ) (x : ℤ × B),
        VIII11C.Xm χ ω m C D s x →
          (s + 1 ≤ x.1 →
              (∃ (n : B → ℝ),
                  (∀ (j : B), 0 ≤ n j) ∧
                    VIII11C.upm χ ω D s (FANPLACE.dd χ x) =
                      FANPLACE.dd χ x + ∑ j : B, if (s, j) ∈ D then n j • FANPLACE.dd χ (s, j) else 0) ∧
                ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                  FANCONE.Can χ ω s (VIII11C.upm χ ω D s (FANPLACE.dd χ x)) Z e →
                    ∀ z ∈ Z,
                      VIII11C.Xm χ ω m C D (s + 1) z ∧
                        ∀ b ∈ D, b.1 = s → FANPLACE.ip M (FANPLACE.dd χ z) (FANPLACE.ll χ ω (b.1 + 2, b.2)) = 0) ∧
            (x.1 ≤ s + ↑χ.order - 2 →
              (∃ (n : B → ℝ),
                  (∀ (j : B), 0 ≤ n j) ∧
                    VIII11C.dnm χ ω C s (FANPLACE.dd χ x) =
                      FANPLACE.dd χ x +
                        ∑ j : B, if (s - 1, j) ∈ C then n j • FANPLACE.dd χ (VIII11C.hk cs χ st 1 (s - 1, j)) else 0) ∧
                ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ),
                  FANCONE.Can χ ω s (VIII11C.dnm χ ω C s (FANPLACE.dd χ x)) Z e →
                    ∀ z ∈ Z, VIII11C.Xm χ ω m C D (s - 1) z)) ∧
      ∀ (s : ℤ) (v : B →₀ ℝ),
        VIII11C.Km χ ω m C D s v →
          VIII11C.Km χ ω m C D (s + 1) (VIII11C.upm χ ω D s v) ∧ VIII11C.Km χ ω m C D (s - 1) (VIII11C.dnm χ ω C s v)
```

Uses: [`VIII11C.Xm`](VERIFY-DEFINITIONS-3.md#def-viii11c-xm), [`VIII11C.hk`](VERIFY-DEFINITIONS-3.md#def-viii11c-hk), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.Km`](VERIFY-DEFINITIONS-3.md#def-viii11c-km), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANCONE.Can`](VERIFY-DEFINITIONS-2.md#def-fancone-can), [`VIII11C.upm`](VERIFY-DEFINITIONS-3.md#def-viii11c-upm), [`VIII11C.dnm`](VERIFY-DEFINITIONS-3.md#def-viii11c-dnm), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mspan"></a>
**`VIII11C.MSPAN`** (line 212). Lemma 11.13: the cone `K_s` spans `V_s`.

```lean
def VIII11C.MSPAN : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) ↦
  ∀ (s : ℤ), Submodule.span ℝ {v : B →₀ ℝ | VIII11C.Km χ ω m C D s v} = VIII11C.VV χ m C D s
```

Uses: [`VIII11C.Km`](VERIFY-DEFINITIONS-3.md#def-viii11c-km), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.VV`](VERIFY-DEFINITIONS-3.md#def-viii11c-vv).

<a id="def-viii11c-perr"></a>
**`VIII11C.Perr`** (line 216). `p` is the positive eigenvector `(ρ_i)` of `Γ`.

```lean
def VIII11C.Perr : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (p : B → ℝ) ↦
  (∀ (i : B), 0 < p i) ∧ (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / ↑χ.order)) • p
```

Uses: [`FANPERRON.Gam`](VERIFY-DEFINITIONS-2.md#def-fanperron-gam), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-weights"></a>
**`VIII11C.WEIGHTS`** (line 219). The setting of 11.14 and 11.15: `(ρ_i)` exists; for `q > 0` the angle `η` exists; for each such angle `φ_1` and `φ_2` are positive on `[1, h]`, and for `ν = 1, 2` the minimum in the definition of `W^ν_s(v)`, `v ≥ 0` in frame `s`, exists, is positive for `v ≠ 0`, and `W^ν_s` is sublinear.

```lean
def VIII11C.WEIGHTS : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  (∃ (p : B → ℝ), VIII11C.Perr χ p) ∧
    (∀ (q : ℝ), 0 < q → ∃ (η : ℝ), VIII11C.Eta χ.order q η) ∧
      ∀ (p : B → ℝ) (q η : ℝ),
        VIII11C.Perr χ p →
          VIII11C.Eta χ.order q η →
            ∀ (φ : ℝ → ℝ),
              φ = VIII11C.ph1 η ∨ φ = VIII11C.ph2 q η →
                (∀ (u : ℝ), 1 ≤ u → u ≤ ↑χ.order → 0 < φ u) ∧
                  ∀ (s : ℤ),
                    (∀ (v : B →₀ ℝ),
                        FANPLACE.Nonneg χ ω s v →
                          IsLeast {r : ℝ | VIII11C.ExpW χ p φ s v r} (VIII11C.WtW χ p φ s v) ∧
                            (v ≠ 0 → 0 < VIII11C.WtW χ p φ s v) ∧
                              ∀ (r : ℝ), 0 ≤ r → VIII11C.WtW χ p φ s (r • v) = r * VIII11C.WtW χ p φ s v) ∧
                      ∀ (v v' : B →₀ ℝ),
                        FANPLACE.Nonneg χ ω s v →
                          FANPLACE.Nonneg χ ω s v' →
                            VIII11C.WtW χ p φ s (v + v') ≤ VIII11C.WtW χ p φ s v + VIII11C.WtW χ p φ s v'
```

Uses: [`VIII11C.WtW`](VERIFY-DEFINITIONS-3.md#def-viii11c-wtw), [`VIII11C.ph2`](VERIFY-DEFINITIONS-3.md#def-viii11c-ph2), [`VIII11C.Eta`](VERIFY-DEFINITIONS-3.md#def-viii11c-eta), [`VIII11C.ExpW`](VERIFY-DEFINITIONS-3.md#def-viii11c-expw), [`VIII11C.ph1`](VERIFY-DEFINITIONS-3.md#def-viii11c-ph1), [`FANPLACE.Nonneg`](VERIFY-DEFINITIONS-2.md#def-fanplace-nonneg), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Perr`](VERIFY-DEFINITIONS-3.md#def-viii11c-perr), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mmono"></a>
**`VIII11C.MMONO`** (line 228). Lemma 11.14 (1), (2).

```lean
def VIII11C.MMONO : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  ∀ (p : B → ℝ) (q η : ℝ),
    VIII11C.Perr χ p →
      VIII11C.Eta χ.order q η →
        ∀ (s : ℤ) (v v' : B →₀ ℝ),
          VIII11C.Btw cs χ ω s v' v →
            ((∀ (y : ℤ × B),
                  FANPLACE.Pl χ y →
                    y.1 = s + 1 → FANPLACE.ip M v' (FANPLACE.ll χ ω y) = FANPLACE.ip M v (FANPLACE.ll χ ω y)) →
                VIII11C.WtW χ p (VIII11C.ph2 q η) s v' ≤ VIII11C.WtW χ p (VIII11C.ph2 q η) s v) ∧
              ((∀ (y : ℤ × B),
                  FANPLACE.Pl χ y →
                    y.1 = s → FANPLACE.ip M v' (FANPLACE.ll χ ω y) = FANPLACE.ip M v (FANPLACE.ll χ ω y)) →
                VIII11C.WtW χ p (VIII11C.ph1 η) s v' ≤ VIII11C.WtW χ p (VIII11C.ph1 η) s v)
```

Uses: [`VIII11C.WtW`](VERIFY-DEFINITIONS-3.md#def-viii11c-wtw), [`VIII11C.ph2`](VERIFY-DEFINITIONS-3.md#def-viii11c-ph2), [`VIII11C.Eta`](VERIFY-DEFINITIONS-3.md#def-viii11c-eta), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.ph1`](VERIFY-DEFINITIONS-3.md#def-viii11c-ph1), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`VIII11C.Btw`](VERIFY-DEFINITIONS-3.md#def-viii11c-btw), [`VIII11C.Perr`](VERIFY-DEFINITIONS-3.md#def-viii11c-perr), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mcontract"></a>
**`VIII11C.MCONTRACT`** (line 234). Proposition 11.15.

```lean
def VIII11C.MCONTRACT : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) ↦
  ∀ (p : B → ℝ) (q η : ℝ),
    VIII11C.Perr χ p →
      VIII11C.Eta χ.order q η →
        ∀ (s : ℤ) (v : B →₀ ℝ),
          VIII11C.Km χ ω m C D s v →
            VIII11C.WtW χ p (VIII11C.ph2 q η) s v +
                  q * VIII11C.WtW χ p (VIII11C.ph2 q η) (s - 1) (VIII11C.dnm χ ω C s v) ≤
                (1 + q ^ 2 + 2 * q * Real.cos η) * VIII11C.WtW χ p (VIII11C.ph1 η) s v ∧
              VIII11C.WtW χ p (VIII11C.ph1 η) s v +
                  q * VIII11C.WtW χ p (VIII11C.ph1 η) (s + 1) (VIII11C.upm χ ω D s v) ≤
                VIII11C.WtW χ p (VIII11C.ph2 q η) s v
```

Uses: [`VIII11C.WtW`](VERIFY-DEFINITIONS-3.md#def-viii11c-wtw), [`VIII11C.ph2`](VERIFY-DEFINITIONS-3.md#def-viii11c-ph2), [`VIII11C.Eta`](VERIFY-DEFINITIONS-3.md#def-viii11c-eta), [`VIII11C.Km`](VERIFY-DEFINITIONS-3.md#def-viii11c-km), [`VIII11C.ph1`](VERIFY-DEFINITIONS-3.md#def-viii11c-ph1), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.upm`](VERIFY-DEFINITIONS-3.md#def-viii11c-upm), [`VIII11C.dnm`](VERIFY-DEFINITIONS-3.md#def-viii11c-dnm), [`VIII11C.Perr`](VERIFY-DEFINITIONS-3.md#def-viii11c-perr), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mnext"></a>
**`VIII11C.MNEXT`** (line 240). Lemma 11.20. `N` is the set of all lifts of `n - 1` pairwise compatible `m`-labels (it has `n - 1` places in the window `[0, L - 1]`); `f` is the map `b ↦ b_1`; `g e` is `c_e`.

```lean
def VIII11C.MNEXT : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (N : Set (ℤ × B)),
    VIII11C.Comp χ ω st m N →
      {x : ℤ × B | x ∈ N ∧ 0 ≤ x.1 ∧ x.1 < VIII11C.per χ m}.ncard + 1 = Fintype.card B →
        ∃ (f : ℤ × B → ℤ × B),
          (∀ (b : ℤ × B),
              VIII11C.Cpl χ ω st m N b →
                VIII11C.Cpl χ ω st m N (f b) ∧
                  b.1 + 2 ≤ (f b).1 ∧
                    (f b).1 ≤ b.1 + ↑χ.order ∧
                      ∃ (c : ℝ) (g : ℤ × B →₀ ℝ),
                        0 < c ∧
                          (∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < (f b).1) ∧
                            (c • FANPLACE.dd χ (f b) =
                                -FANPLACE.dd χ b + g.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FANPLACE.dd χ e) ∧
                              FANPLACE.ip M (FANPLACE.dd χ b) (FANPLACE.ll χ ω (f b)) = -1 / c) ∧
            Set.BijOn f {b : ℤ × B | VIII11C.Cpl χ ω st m N b} {b : ℤ × B | VIII11C.Cpl χ ω st m N b}
```

Uses: [`VIII11C.Cpl`](VERIFY-DEFINITIONS-3.md#def-viii11c-cpl), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII11C.per`](VERIFY-DEFINITIONS-3.md#def-viii11c-per), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Comp`](VERIFY-DEFINITIONS-3.md#def-viii11c-comp), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mrays"></a>
**`VIII11C.MRAYS`** (line 248). The formula (mrays) for the vectors of a vertex: it does not depend on the lift.

```lean
def VIII11C.MRAYS : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (x : ℤ × B) (g : W) (b : Bool),
    FANPLACE.Pl χ x →
      VIII11C.rv χ m
          (b, VIII11C.cls χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x))) =
        (ROTCM.rotL B (Real.pi * (↑m * ↑x.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2)))
          (((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x), 0)
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`VIII11C.cls`](VERIFY-DEFINITIONS-3.md#def-viii11c-cls), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`VIII11C.rv`](VERIFY-DEFINITIONS-3.md#def-viii11c-rv), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mwalls"></a>
**`VIII11C.MWALLS`** (line 253). Proposition 11.22.

```lean
def VIII11C.MWALLS : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  ∀ (C D : Set (ℤ × B)) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
    VIII11C.LkP χ ω st m C D A A' →
      (VIII11C.Vs A A').ncard = 2 * Fintype.card B ∧
        ∀ a ∈ VIII11C.Vs A A',
          ∃ (C₁ : Set (ℤ × B)) (D₁ : Set (ℤ × B)) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (E' :
            Set (Set ((ℤ × B) × (B →₀ ℝ)))) (e : Bool × Set ((ℤ × B) × (B →₀ ℝ))),
            VIII11C.LkP χ ω st m C₁ D₁ E E' ∧
              e ∉ VIII11C.Vs A A' ∧
                VIII11C.Vs E E' = insert e (VIII11C.Vs A A' \ {a}) ∧
                  (∀ (C₂ D₂ : Set (ℤ × B)) (F F' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                      VIII11C.LkP χ ω st m C₂ D₂ F F' →
                        VIII11C.Vs A A' \ {a} ⊆ VIII11C.Vs F F' → F = A ∧ F' = A' ∨ F = E ∧ F' = E') ∧
                    ∃ (ℓ : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ),
                      ℓ.ker = Submodule.span ℝ (VIII11C.rv χ m '' (VIII11C.Vs A A' \ {a})) ∧
                        0 < ℓ (VIII11C.rv χ m a) ∧
                          ℓ (VIII11C.rv χ m e) < 0 ∧
                            (∀ z ∈ VIII11C.Cn χ m (VIII11C.Vs A A'), 0 ≤ ℓ z) ∧
                              ∀ z ∈ VIII11C.Cn χ m (VIII11C.Vs E E'), ℓ z ≤ 0
```

Uses: [`VIII11C.Cn`](VERIFY-DEFINITIONS-3.md#def-viii11c-cn), [`VIII11C.LkP`](VERIFY-DEFINITIONS-3.md#def-viii11c-lkp), [`VIII11C.Vs`](VERIFY-DEFINITIONS-3.md#def-viii11c-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.rv`](VERIFY-DEFINITIONS-3.md#def-viii11c-rv).

<a id="def-viii11c-morth"></a>
**`VIII11C.MORTH`** (line 262). Lemma 11.24: the first case, the second case, and the first case for `t = 0`.

```lean
def VIII11C.MORTH : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) ↦
  ∀ (x : ℤ × B) (t : ℤ),
    FANPLACE.Pl χ x →
      ((∀ (y : ℤ × B), FANPLACE.Pl χ y → y.1 = t → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) →
          x.1 ≡ t + 1 [ZMOD ↑χ.order]) ∧
        ((∀ (y : ℤ × B), FANPLACE.Pl χ y → y.1 = t → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.ll χ ω y) = 0) →
            x.1 ≡ t - 1 [ZMOD ↑χ.order]) ∧
          ((∀ (y : ℤ × B), FANPLACE.Pl χ y → y.1 = 0 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0) →
            ∃ (j : B) (k : ℤ), FANPLACE.Pl χ (1, j) ∧ x = VIII11C.hk cs χ st k (1, j))
```

Uses: [`VIII11C.hk`](VERIFY-DEFINITIONS-3.md#def-viii11c-hk), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11c-mstar"></a>
**`VIII11C.MSTAR`** (line 269). Lemma 11.25. The printed `ω_i` is `(1/2) • ω i`.

```lean
def VIII11C.MSTAR : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) ↦
  (∀ (C D : Set (ℤ × B)) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
      VIII11C.LkP χ ω st m C D A A' →
        ∀ (c : B → ℝ),
          (∀ (i : B), 0 < c i) →
            (∑ i : B, c i • (1 / 2) • ω i, 0) ∈ VIII11C.Cn χ m (VIII11C.Vs A A') →
              ∃ (ε : B → Bool), VIII11C.Sgn χ m ω A A' ε) ∧
    ∀ (C D : Set (ℤ × B)) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (C' D' : Set (ℤ × B))
      (E E' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (ε : B → Bool),
      VIII11C.LkP χ ω st m C D A A' →
        VIII11C.LkP χ ω st m C' D' E E' → VIII11C.Sgn χ m ω A A' ε → VIII11C.Sgn χ m ω E E' ε → A = E ∧ A' = E'
```

Uses: [`VIII11C.Cn`](VERIFY-DEFINITIONS-3.md#def-viii11c-cn), [`VIII11C.LkP`](VERIFY-DEFINITIONS-3.md#def-viii11c-lkp), [`VIII11C.Vs`](VERIFY-DEFINITIONS-3.md#def-viii11c-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11C.Sgn`](VERIFY-DEFINITIONS-3.md#def-viii11c-sgn).

## File `Library/Steps/Viii11j.lean`

<a id="def-viii11j-cone"></a>
**`VIII11J.cone`** (line 24). The cone spanned by a set `X` of vectors: all finite sums with coefficients `≥ 0`.

```lean
def VIII11J.cone : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set E → Set E :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (X : Set E) ↦ ↑(Submodule.span NNReal X)
```

<a id="def-viii11j-iscsfan"></a>
**`VIII11J.IsCSFan`** (line 27). it is finite; each cone is simplicial (spanned by linearly independent vectors); each face of a cone of `F` is in `F`; two cones of `F` meet in a common face; the cones cover `E`.

```lean
def VIII11J.IsCSFan : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set (Set E) → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F : Set (Set E)) ↦
  F.Finite ∧
    (∀ σ ∈ F, ∃ (d : ℕ), VIII11M.IsSimp σ d) ∧
      (∀ σ ∈ F, ∀ (τ : Set E), VIII11M.IsFaceOf τ σ → τ ∈ F) ∧
        (∀ σ ∈ F, ∀ σ' ∈ F, VIII11M.IsFaceOf (σ ∩ σ') σ ∧ VIII11M.IsFaceOf (σ ∩ σ') σ') ∧ ⋃₀ F = Set.univ
```

Uses: [`VIII11M.IsSimp`](VERIFY-DEFINITIONS-3.md#def-viii11m-issimp), [`VIII11M.IsFaceOf`](VERIFY-DEFINITIONS.md#def-viii11m-isfaceof).

<a id="def-viii11j-maxc"></a>
**`VIII11J.maxC`** (line 33). The maximal cones of a set `F` of cones.

```lean
def VIII11J.maxC : {E : Type} → Set (Set E) → Set (Set E) :=
fun {E : Type} (F : Set (Set E)) ↦ {T : Set E | Maximal (fun (σ : Set E) ↦ σ ∈ F) T}
```

<a id="def-viii11j-nowall"></a>
**`VIII11J.NoWall`** (line 36). no face of a maximal cone, except this cone, contains `z`.

```lean
def VIII11J.NoWall : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set (Set E) → E → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F : Set (Set E)) (z : E) ↦
  ∀ T ∈ VIII11J.maxC F, ∀ (σ : Set E), VIII11M.IsFaceOf σ T → z ∈ σ → σ = T
```

Uses: [`VIII11M.IsFaceOf`](VERIFY-DEFINITIONS.md#def-viii11m-isfaceof), [`VIII11J.maxC`](VERIFY-DEFINITIONS-3.md#def-viii11j-maxc).

<a id="def-viii11j-wc"></a>
**`VIII11J.wC`** (line 48). The printed weight `ω_i` as a point of `V ⊗ ℂ`.

```lean
def VIII11J.wC : {B : Type} → CoxeterMatrix B → B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (M : CoxeterMatrix B) (i : B) ↦ (TWM.fundW M i, 0)
```

Uses: [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

<a id="def-viii11j-zi"></a>
**`VIII11J.zi`** (line 51). Multiplication by `ζ⁻¹`.

```lean
def VIII11J.zi : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ROTCM.rotL B (-(Real.pi / (↑m * ↑χ.order + 2)))
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11j-hc"></a>
**`VIII11J.HC`** (line 59). The space `ℋ` with the basis `ã`, `a` a lift of `C`.

```lean
@[reducible] def VIII11J.HC : {B : Type} → Set (ℤ × B) → Type :=
fun {B : Type} (C : Set (ℤ × B)) ↦ ↥(Finsupp.supported ℝ ℝ C)
```

<a id="def-viii11j-at"></a>
**`VIII11J.At`** (line 62). `A_t ⊆ ℋ`: the span of the `ã` with `t_a = t`.

```lean
def VIII11J.At : {B : Type} → (C : Set (ℤ × B)) → ℤ → Submodule ℝ (VIII11J.HC C) :=
fun {B : Type} (C : Set (ℤ × B)) (t : ℤ) ↦ Submodule.comap (Finsupp.supported ℝ ℝ C).subtype (VIII11M.Asp C {t})
```

Uses: [`VIII11M.Asp`](VERIFY-DEFINITIONS-3.md#def-viii11m-asp), [`VIII11J.HC`](VERIFY-DEFINITIONS-3.md#def-viii11j-hc).

<a id="def-viii11j-bt"></a>
**`VIII11J.Bt`** (line 65). `B_t ⊆ ℋ`: the span of the `b̃ = ∑ G_ab ã`, `b` a lift of `D`, with `t_b = t`.

```lean
def VIII11J.Bt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ → (C : Set (ℤ × B)) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → ℤ → Submodule ℝ (VIII11J.HC C) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (t : ℤ) ↦
  Submodule.comap (Finsupp.supported ℝ ℝ C).subtype (VIII11M.Bsp χ m C D G {t})
```

Uses: [`VIII11M.Bsp`](VERIFY-DEFINITIONS-3.md#def-viii11m-bsp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11J.HC`](VERIFY-DEFINITIONS-3.md#def-viii11j-hc).

<a id="def-viii11j-rhoc"></a>
**`VIII11J.rhoC`** (line 69). The linear map `ϱ : ℋ → V`, `ϱ(ã) = d_a`.

```lean
def VIII11J.rhoC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (C : Set (ℤ × B)) → VIII11J.HC C →ₗ[ℝ] B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (C : Set (ℤ × B)) ↦
  Finsupp.linearCombination ℝ (FUSSPL.dv χ) ∘ₗ (Finsupp.supported ℝ ℝ C).subtype
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11J.HC`](VERIFY-DEFINITIONS-3.md#def-viii11j-hc).

<a id="def-viii11j-ab4"></a>
**`VIII11J.AB4`** (line 72). The gradings of `ℋ` and the inclusions (4.AB) for a linked pair;.

```lean
def VIII11J.AB4 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) ↦
  DirectSum.IsInternal (VIII11J.At C) ∧
    DirectSum.IsInternal (VIII11J.Bt χ m C D G) ∧
      (∀ (T : ℤ), VIII11J.Bt χ m C D G T ≤ ⨆ t ∈ Set.Icc (T - ↑χ.order) T, VIII11J.At C t) ∧
        (∀ (t : ℤ), VIII11J.At C t ≤ ⨆ T ∈ Set.Icc t (t + ↑χ.order), VIII11J.Bt χ m C D G T) ∧
          ∀ (s : ℤ),
            Submodule.map (Finsupp.supported ℝ ℝ C).subtype (REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s) =
              VIII11M.Cut χ m C D G s
```

Uses: [`REM8.cutS`](VERIFY-DEFINITIONS-3.md#def-rem8-cuts), [`VIII11J.At`](VERIFY-DEFINITIONS-3.md#def-viii11j-at), [`VIII11J.Bt`](VERIFY-DEFINITIONS-3.md#def-viii11j-bt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut), [`VIII11J.HC`](VERIFY-DEFINITIONS-3.md#def-viii11j-hc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11j-ud4"></a>
**`VIII11J.UD4`** (line 79). `α s`, `β s`, `P s` are the projections `π^A_{<s}`, `π^B_{≥s}` and the projection of `ℋ` onto `𝒱_s = A_{<s} ∩ B_{≥s}` along `B_{<s} ⊕ A_{≥s}`; on `𝒱_s`, `Up = P (s + 1)` and `Dn = P (s - 1)`; `σ` is the shift `sh_m`.

```lean
def VIII11J.UD4 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) ↦
  ∃ (α : ℤ → VIII11J.HC C →ₗ[ℝ] VIII11J.HC C) (β : ℤ → VIII11J.HC C →ₗ[ℝ] VIII11J.HC C) (P :
    ℤ → VIII11J.HC C →ₗ[ℝ] VIII11J.HC C) (σ : VIII11J.HC C ≃ₗ[ℝ] VIII11J.HC C),
    (∀ (w : VIII11J.HC C), ↑(σ w) = (VIII11M.shH χ st m) ↑w) ∧
      (∀ (s : ℤ),
          (∀ z ∈ REM8.prt (VIII11J.At C) (Set.Iio s), (α s) z = z) ∧
            (∀ z ∈ REM8.prt (VIII11J.At C) (Set.Ici s), (α s) z = 0) ∧
              (∀ z ∈ REM8.prt (VIII11J.Bt χ m C D G) (Set.Ici s), (β s) z = z) ∧
                ∀ z ∈ REM8.prt (VIII11J.Bt χ m C D G) (Set.Iio s), (β s) z = 0) ∧
        ∀ (s : ℤ),
          REM8.prt (VIII11J.Bt χ m C D G) (Set.Iio s) ≤ REM8.prt (VIII11J.At C) (Set.Iio s) ∧
            REM8.prt (VIII11J.At C) (Set.Ici s) ≤ REM8.prt (VIII11J.Bt χ m C D G) (Set.Ici s) ∧
              REM8.prt (VIII11J.Bt χ m C D G) (Set.Iio s) ⊔ REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s =
                  REM8.prt (VIII11J.At C) (Set.Iio s) ∧
                Disjoint (REM8.prt (VIII11J.Bt χ m C D G) (Set.Iio s))
                    (REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s) ∧
                  IsCompl (REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s)
                      (REM8.prt (VIII11J.Bt χ m C D G) (Set.Iio s) ⊔ REM8.prt (VIII11J.At C) (Set.Ici s)) ∧
                    REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s ≤
                        REM8.prt (VIII11J.At C) (Set.Icc (s - ↑χ.order) (s - 1)) ∧
                      Set.InjOn ⇑(VIII11J.rhoC χ C) ↑(REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s) ∧
                        (∀ (z : VIII11J.HC C),
                            (P s) z ∈ REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s ∧
                              z - (P s) z ∈
                                REM8.prt (VIII11J.Bt χ m C D G) (Set.Iio s) ⊔ REM8.prt (VIII11J.At C) (Set.Ici s)) ∧
                          P s = α s ∘ₗ β s ∧
                            P s = β s ∘ₗ α s ∧
                              (∀ w ∈ REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s,
                                  w - (P (s + 1)) w ∈ VIII11J.Bt χ m C D G s ∧
                                    w - (P (s - 1)) w ∈ VIII11J.At C (s - 1) ∧
                                      ∀ (k : ℕ),
                                        Nat.rec w (fun (i : ℕ) (u : VIII11J.HC C) ↦ (P (s + ↑i + 1)) u) k =
                                            (β (s + ↑k)) w ∧
                                          Nat.rec w (fun (i : ℕ) (u : VIII11J.HC C) ↦ (P (s - ↑i - 1)) u) k =
                                            (α (s - ↑k)) w) ∧
                                Submodule.map (↑σ) (REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s) =
                                    REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) (s + VIII11M.Lp χ m) ∧
                                  (∀ (z : VIII11J.HC C), (P (s + VIII11M.Lp χ m)) (σ z) = σ ((P s) z)) ∧
                                    ∀ w ∈ REM8.cutS (VIII11J.At C) (VIII11J.Bt χ m C D G) s,
                                      (∀ (y : ℤ × B),
                                          FUSSPL.IsPl χ y →
                                            y.1 = s + 1 ∨ y.1 = s + 2 →
                                              ((VIII11M.ip M) ((VIII11J.rhoC χ C) ((P (s + 1)) w))) (FUSSPL.lv χ y) =
                                                if y.1 = s + 2 ∧ (s, y.2) ∈ D then 0
                                                else ((VIII11M.ip M) ((VIII11J.rhoC χ C) w)) (FUSSPL.lv χ y)) ∧
                                        ∀ (y : ℤ × B),
                                          FUSSPL.IsPl χ y →
                                            y.1 = s - 1 ∨ y.1 = s →
                                              ((VIII11M.ip M) ((VIII11J.rhoC χ C) ((P (s - 1)) w))) (FUSSPL.lv χ y) =
                                                if y.1 = s - 1 ∧ y ∈ C then 0
                                                else ((VIII11M.ip M) ((VIII11J.rhoC χ C) w)) (FUSSPL.lv χ y)
```

Uses: [`REM8.cutS`](VERIFY-DEFINITIONS-3.md#def-rem8-cuts), [`VIII11J.At`](VERIFY-DEFINITIONS-3.md#def-viii11j-at), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.ip`](VERIFY-DEFINITIONS.md#def-viii11m-ip), [`REM8.prt`](VERIFY-DEFINITIONS-3.md#def-rem8-prt), [`VIII11J.Bt`](VERIFY-DEFINITIONS-3.md#def-viii11j-bt), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`VIII11J.rhoC`](VERIFY-DEFINITIONS-3.md#def-viii11j-rhoc), [`VIII11J.HC`](VERIFY-DEFINITIONS-3.md#def-viii11j-hc), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11j-gkz"></a>
**`VIII11J.GKZ`** (line 104). Corollary 3.11 for `m`: `G(z) K(z⁻¹) = 1`, `det (G_ab) ≠ 0` and `det G(z) = det(G_ab) z^e`, with `G(z) = (G_ab z^(E_ab))` and `K(z) = (K_ba z^(E_ab))`; `x` and `z` list the `m`-labels of `C` and `D`.

```lean
def VIII11J.GKZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          [DecidableEq B] →
            F16.Bicolouring cs →
              (B → B) → ℕ → (ℤ × B → ℤ × B → ℝ) → (ℤ × B → ℤ × B → ℝ) → (B → ℤ × B) → (B → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} [DecidableEq B]
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (G K : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B) ↦
  ((Matrix.of fun (i j : B) ↦
          LaurentPolynomial.C (VIII11M.Gm χ st m G x z i j) * LaurentPolynomial.T (VIII11M.Eab χ st m (x i) (z j))) *
        Matrix.of fun (j i : B) ↦
          LaurentPolynomial.C (VIII11M.Km χ st m K x z j i) * LaurentPolynomial.T (-VIII11M.Eab χ st m (x i) (z j))) =
      1 ∧
    (VIII11M.Gm χ st m G x z).det ≠ 0 ∧
      ∃ (e : ℤ),
        (Matrix.of fun (i j : B) ↦
              LaurentPolynomial.C (VIII11M.Gm χ st m G x z i j) *
                LaurentPolynomial.T (VIII11M.Eab χ st m (x i) (z j))).det =
          LaurentPolynomial.C (VIII11M.Gm χ st m G x z).det * LaurentPolynomial.T e
```

Uses: [`VIII11M.Km`](VERIFY-DEFINITIONS-3.md#def-viii11m-km), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm).

<a id="def-viii11j-s4m"></a>
**`VIII11J.S4M`** (line 113). Section 11.3 for each linked pair:

```lean
def VIII11J.S4M : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → [DecidableEq B] → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [DecidableEq B]
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
    (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (G K : ℤ × B → ℤ × B → ℝ),
    VIII11M.Fct χ st m C y f A →
      VIII11M.Fct χ st m D y' f' A' →
        VIII11M.Linked χ st m A A' →
          VIII11M.IsG χ m C D G →
            VIII11M.IsK χ m C D K →
              VIII11J.AB4 χ m C D G ∧
                VIII11J.UD4 χ st m C D G ∧
                  ∀ (x z : B → ℤ × B), VIII11M.Enu χ st m C x → VIII11M.Enu χ st m D z → VIII11J.GKZ χ st m G K x z
```

Uses: [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11J.UD4`](VERIFY-DEFINITIONS-3.md#def-viii11j-ud4), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11J.AB4`](VERIFY-DEFINITIONS-3.md#def-viii11j-ab4), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.IsK`](VERIFY-DEFINITIONS-3.md#def-viii11m-isk), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`VIII11J.GKZ`](VERIFY-DEFINITIONS-3.md#def-viii11j-gkz).

<a id="def-viii11j-cl1"></a>
**`VIII11J.cl1`** (line 123). The class `[x; y]` for `m = 1`, as the print defines it in Section 3: the relation `[sh x; -y] = [x; y]`, `sh = sh_1`, `sh x = x[1]⁺ = (t + h + 2, i*)`.

```lean
def VIII11J.cl1 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) (y : B →₀ ℝ) ↦
  {q : (ℤ × B) × (B →₀ ℝ) |
    Relation.EqvGen
      (fun (p p' : (ℤ × B) × (B →₀ ℝ)) ↦ p' = (((FUSSPL.up χ st p.1).1 + 2, (FUSSPL.up χ st p.1).2), -p.2)) (x, y) q}
```

Uses: [`FUSSPL.up`](VERIFY-DEFINITIONS-2.md#def-fusspl-up), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11j-rem1"></a>
**`VIII11J.REM1`** (line 127). The remark after (11.mRS): for `m = 1` the maps `R`, `S_1`, `S_2` of (11.mRS), on the classes `[x; y]`, are the maps (5.RS): `R[x; y] = [x⁺; y]`, `S_1[(t,i); y] = [(-t,i); y]`, `S_2[(t,i); y] = [(-t-2,i); y]`; and the classes for `m = 1` are the classes of Section 3.

```lean
def VIII11J.REM1 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) ↦
  ∀ (x : ℤ × B) (y : B →₀ ℝ),
    VIII11M.cl χ st 1 x y = VIII11J.cl1 χ st x y ∧
      VIII11M.cl χ st 1 (VIII11M.dn χ st x) (-y) = VIII11M.cl χ st 1 (x.1 + 2, x.2) y ∧
        VIII11M.Rm χ st (VIII11M.cl χ st 1 x y) = VIII11M.cl χ st 1 (x.1 + 2, x.2) y ∧
          VIII11M.S1 (VIII11M.cl χ st 1 x y) = VIII11M.cl χ st 1 (-x.1, x.2) y ∧
            VIII11M.S2 χ st (VIII11M.cl χ st 1 x y) = VIII11M.cl χ st 1 (-x.1 - 2, x.2) y
```

Uses: [`VIII11M.dn`](VERIFY-DEFINITIONS-3.md#def-viii11m-dn), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl), [`VIII11J.cl1`](VERIFY-DEFINITIONS-3.md#def-viii11j-cl1).

<a id="def-viii11j-t111"></a>
**`VIII11J.T111`** (line 144). Source. The fan paper, Theorem 6.1 (the fan of the m-cluster parking complex, m >= 2), all four parts; the last two clauses are the remark on general points after it.

```lean
def VIII11J.T111 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧
      VIII11J.IsCSFan (VIII11M.Fanm χ st m) ∧
        VIII11J.maxC (VIII11M.Fanm χ st m) = VIII11M.Cns χ st m ∧
          ∀ T ∈ VIII11J.maxC (VIII11M.Fanm χ st m), VIII11M.IsSimp T (2 * Fintype.card B)) ∧
    ((∀ (b : Bool),
          ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
            VIII11J.rp χ m b v ≠ 0 ∧
              ∀ (b' : Bool),
                ∀ v' ∈ F16.verts (P1OF.cpfL cs χ m),
                  VIII11J.cone {VIII11J.rp χ m b v} = VIII11J.cone {VIII11J.rp χ m b' v'} → b = b' ∧ v = v') ∧
        {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) | σ ∈ VIII11M.Fanm χ st m ∧ VIII11M.IsSimp σ 1} =
          {σ : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
            ∃ (b : Bool), ∃ v ∈ F16.verts (P1OF.cpfL cs χ m), σ = VIII11J.cone {VIII11J.rp χ m b v}}) ∧
      (∀ (b : Bool),
          ∀ A ⊆ F16.verts (P1OF.cpfL cs χ m),
            VIII11J.cone (VIII11J.rp χ m b '' ↑A) ∈ VIII11M.Fanm χ st m ↔ A ∈ P1OF.cpfL cs χ m) ∧
        ((∀ (w : W),
              (fun (σ : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑(FUSSRAY.wL cs w) '' σ) '' VIII11M.Fanm χ st m =
                VIII11M.Fanm χ st m) ∧
            (fun (σ : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑(VIII11M.ze χ m) '' σ) '' VIII11M.Fanm χ st m =
                VIII11M.Fanm χ st m ∧
              (fun (σ : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑(VIII11M.cjL B) '' σ) '' VIII11M.Fanm χ st m =
                VIII11M.Fanm χ st m) ∧
          (∀ T ∈ VIII11J.maxC (VIII11M.Fanm χ st m),
              ∑ i : B, VIII11J.wC M i ∈ T →
                (∀ (i : B),
                    VIII11M.IsFaceOf (VIII11J.cone {VIII11J.wC M i}) T ∧
                      VIII11M.IsSimp (VIII11J.cone {VIII11J.wC M i}) 1) ∧
                  ∀ (σ : Set ((B →₀ ℝ) × (B →₀ ℝ))),
                    VIII11M.IsFaceOf σ T →
                      VIII11M.IsSimp σ 1 →
                        ∃ (i : B),
                          σ = VIII11J.cone {VIII11J.wC M i} ∨
                            σ = VIII11J.cone {(VIII11M.ze χ m) (VIII11J.wC M i)} ∨
                              σ = VIII11J.cone {(VIII11J.zi χ m) (VIII11J.wC M i)}) ∧
            (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                VIII11J.NoWall (VIII11M.Fanm χ st m) z →
                  ∃! T : Set ((B →₀ ℝ) × (B →₀ ℝ)), T ∈ VIII11J.maxC (VIII11M.Fanm χ st m) ∧ z ∈ T) ∧
              ∀ (p : (B →₀ ℝ) × (B →₀ ℝ)),
                ∃ (d : (B →₀ ℝ) × (B →₀ ℝ)), ∀ (ε : ℝ), 0 < ε → VIII11J.NoWall (VIII11M.Fanm χ st m) (p + ε • d)
```

Uses: [`VIII11M.cjL`](VERIFY-DEFINITIONS-3.md#def-viii11m-cjl), [`VIII11J.NoWall`](VERIFY-DEFINITIONS-3.md#def-viii11j-nowall), [`VIII11M.ze`](VERIFY-DEFINITIONS-3.md#def-viii11m-ze), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`VIII11J.rp`](VERIFY-DEFINITIONS.md#def-viii11j-rp), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm), [`VIII11J.zi`](VERIFY-DEFINITIONS-3.md#def-viii11j-zi), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsSimp`](VERIFY-DEFINITIONS-3.md#def-viii11m-issimp), [`VIII11J.cone`](VERIFY-DEFINITIONS-3.md#def-viii11j-cone), [`VIII11J.wC`](VERIFY-DEFINITIONS-3.md#def-viii11j-wc), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`VIII11M.IsFaceOf`](VERIFY-DEFINITIONS.md#def-viii11m-isfaceof), [`VIII11J.IsCSFan`](VERIFY-DEFINITIONS-3.md#def-viii11j-iscsfan), [`VIII11M.Cns`](VERIFY-DEFINITIONS.md#def-viii11m-cns), [`VIII11J.maxC`](VERIFY-DEFINITIONS-3.md#def-viii11j-maxc).

<a id="def-viii11j-isrp"></a>
**`VIII11J.IsRp`** (line 193). y] = [x[-1]; -y]`, as a permutation of the vertices `(a, y)` of `CPF^(m)(W)`: the vertex `(a, y)` has the class `Th (a, y) = [x;.

```lean
def VIII11J.IsRp : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (B → B) → (m : ℕ) → ((B →₀ ℝ) × ℕ → ℤ × B) → Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (p : (B →₀ ℝ) × ℕ → ℤ × B)
    (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) ↦
  ∀ (v : VIII1STEP.VS (P1OF.cpfL cs χ m)), VIII11M.Th χ st m p ↑(R v) = VIII11M.Rm χ st (VIII11M.Th χ st m p ↑v)
```

Uses: [`VIII11M.Th`](VERIFY-DEFINITIONS-3.md#def-viii11m-th), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-viii11j-isresm"></a>
**`VIII11J.IsResm`** (line 198). `θ` is the restriction of `R^j ∘ w` to `CPF^(m)(W)_Y`, `q = (j, w)`, `w (a, y) = (a, w y)`.

```lean
def VIII11J.IsResm : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (m : ℕ) →
                Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)) →
                  (Y : Submodule ℝ (B →₀ ℝ)) → ℤ × W → Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) (Y : Submodule ℝ (B →₀ ℝ))
    (q : ℤ × W) (θ : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y))) ↦
  ∀ (v : VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)) (u : VIII1STEP.VS (P1OF.cpfL cs χ m)),
    ↑u = R3EVEN.fuAct cs q.2 ↑v → ↑(θ v) = ↑((R ^ q.1) u)
```

Uses: [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-viii11j-thetar"></a>
**`VIII11J.ThetaR`** (line 203). `Θ_H`: the group of permutations of the vertices of `CPF^(m)(W)_Y` that the restrictions of the `R^j ∘ w`, `(j, w) ∈ H`, generate.

```lean
def VIII11J.ThetaR : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (m : ℕ) →
                Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)) →
                  (Y : Submodule ℝ (B →₀ ℝ)) →
                    Set (ℤ × W) → Subgroup (Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y))) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) (Y : Submodule ℝ (B →₀ ℝ))
    (H : Set (ℤ × W)) ↦
  Subgroup.closure {θ : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)) | ∃ q ∈ H, VIII11J.IsResm χ m R Y q θ}
```

Uses: [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`VIII11J.IsResm`](VERIFY-DEFINITIONS-3.md#def-viii11j-isresm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-viii11j-eigr"></a>
**`VIII11J.eigR`** (line 207). `{z ∈ Y ⊗ ℂ : w z = exp(-2πij/(mh+2)) z for all (j, w) ∈ H}`, a complex subspace of `V ⊗ ℂ`.

```lean
def VIII11J.eigR : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Submodule.baseChange ℂ Y ⊓
    ⨅ q ∈ H,
      Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) q.2))
        (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑q.1) / (↑m * ↑χ.order + 2)))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11j-c112"></a>
**`VIII11J.C112`** (line 212). Corollary 11.2 (1), with the printed rotation `R`.

```lean
def VIII11J.C112 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  ∀ (p : (B →₀ ℝ) × ℕ → ℤ × B),
    (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) →
      (∃! R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m)), VIII11J.IsRp χ st m p R) ∧
        (∀ (w : W),
            ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
              R3EVEN.fuAct cs w v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                VIII11M.Th χ st m p (R3EVEN.fuAct cs w v) = VIII11M.Wa cs w (VIII11M.Th χ st m p v)) ∧
          ∀ (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))),
            VIII11J.IsRp χ st m p R →
              VIII1STEP.IsAutP (P1OF.cpfL cs χ m) R ∧
                ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
                  (∀ t ∈ D, cs.IsReflection t) →
                    Y = ROTCM.fixSet cs D →
                      ∀ (H : Set (ℤ × W)),
                        (∀ q ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) q.2) Y = Y) →
                          (∀ q ∈ H,
                              ∃! θ : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)), VIII11J.IsResm χ m R Y q θ) ∧
                            (∀ θ ∈ VIII11J.ThetaR χ m R Y H, VIII1STEP.IsAutP (FUSSRAY.cpfmOn cs χ m Y) θ) ∧
                              F1.IsPure (VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (VIII11J.ThetaR χ m R Y H)) ∧
                                F1.dim (VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (VIII11J.ThetaR χ m R Y H)) =
                                    ↑(Module.finrank ℂ ↥(VIII11J.eigR χ m Y H)) - 1 ∧
                                  F1.IsCM (VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (VIII11J.ThetaR χ m R Y H))
```

Uses: [`VIII11M.Th`](VERIFY-DEFINITIONS-3.md#def-viii11m-th), [`FUSSRAY.cpfmOn`](VERIFY-DEFINITIONS-2.md#def-fussray-cpfmon), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`VIII11J.eigR`](VERIFY-DEFINITIONS-3.md#def-viii11j-eigr), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`VIII11J.IsRp`](VERIFY-DEFINITIONS-3.md#def-viii11j-isrp), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`VIII11J.IsResm`](VERIFY-DEFINITIONS-3.md#def-viii11j-isresm), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY-DEFINITIONS.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`VIII11J.ThetaR`](VERIFY-DEFINITIONS-3.md#def-viii11j-thetar), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp), [`VIII11M.PlOf`](VERIFY-DEFINITIONS-3.md#def-viii11m-plof).

<a id="def-viii11j-match"></a>
**`VIII11J.MATCH`** (line 247). the printed weights are `ω_i = fundW M i`, the basis dual to the simple roots.

```lean
def VIII11J.MATCH : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (∀ (i j : B), ((VIII11M.ip M) (F16.simpleRoot j)) (TWM.fundW M i) = if j = i then 1 else 0) ∧
    F16.longest cs Set.univ = FUSSPL.Fw χ ↑χ.order ∧
      ∀ (ω : B → B →₀ ℝ),
        F74.IsFundamentalWeights M ω →
          (∀ (i : B), (1 / 2) • ω i = TWM.fundW M i) ∧
            (∀ (x : ℤ × B),
                FANPLACE.dd χ x = FUSSPL.dv χ x ∧
                  FANPLACE.ll χ ω x = FUSSPL.lv χ x ∧ (FANPLACE.Pl χ x ↔ FUSSPL.IsPl χ x)) ∧
              (∀ (C : Set (ℤ × B)), VIII11C.MCl χ ω st m C ↔ VIII11M.IsCl χ st m C) ∧
                (∀ (C : Set (ℤ × B)) (g : W) (s : ℤ),
                    VIII11C.MCl χ ω st m C → VIII11C.Fct χ ω st m C g s ∈ VIII11M.Fcs χ st m) ∧
                  (∀ (v v' : Set ((ℤ × B) × (B →₀ ℝ))), VIII11C.Lkd χ ω st m v v' ↔ VIII11M.LkV χ st m v v') ∧
                    (∀ (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                        (∃ (C : Set (ℤ × B)) (D : Set (ℤ × B)), VIII11C.LkP χ ω st m C D A A') ↔
                          A ∈ VIII11M.Fcs χ st m ∧ A' ∈ VIII11M.Fcs χ st m ∧ VIII11M.Linked χ st m A A') ∧
                      ∀ (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                        VIII11C.Cn χ m (VIII11C.Vs A A') = ↑(VIII11M.tau χ m A A')
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`VIII11C.Cn`](VERIFY-DEFINITIONS-3.md#def-viii11c-cn), [`VIII11C.Lkd`](VERIFY-DEFINITIONS-3.md#def-viii11c-lkd), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11C.MCl`](VERIFY-DEFINITIONS-3.md#def-viii11c-mcl), [`F16.longest`](VERIFY-DEFINITIONS-2.md#def-f16-longest), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`VIII11M.ip`](VERIFY-DEFINITIONS.md#def-viii11m-ip), [`VIII11C.LkP`](VERIFY-DEFINITIONS-3.md#def-viii11c-lkp), [`VIII11M.tau`](VERIFY-DEFINITIONS.md#def-viii11m-tau), [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`VIII11C.Vs`](VERIFY-DEFINITIONS-3.md#def-viii11c-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`VIII11M.LkV`](VERIFY-DEFINITIONS.md#def-viii11m-lkv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`VIII11C.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11c-fct), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11j-om"></a>
**`VIII11J.om`** (line 287). 

```lean
def VIII11J.om : {B : Type} → CoxeterMatrix B → B → B →₀ ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (i : B) ↦ 2 • TWM.fundW M i
```

Uses: [`TWM.fundW`](VERIFY-DEFINITIONS.md#def-twm-fundw).

## File `Library/Steps/Viii11m.lean`

<a id="def-viii11m-cs"></a>
**`VIII11M.Cs`** (line 489). `C_s`: the product of the reflections `F_s s_i F_s⁻¹` in the roots `d_a`, `a = (s, i) ∈ C`.

```lean
def VIII11M.Cs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℤ × B) → ℤ → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (C : Set (ℤ × B)) (s : ℤ) ↦
  (List.map (fun (i : B) ↦ FUSSPL.Fw χ s * cs.simple i * (FUSSPL.Fw χ s)⁻¹) {i : B | (s, i) ∈ C}.toList).prod
```

Uses: [`FUSSPL.Fw`](VERIFY-DEFINITIONS.md#def-fusspl-fw), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-fct"></a>
**`VIII11M.Fct`** (line 493). `A` is a facet over the `m`-cluster `C` with the vectors `y_a` and the elements `f_s`.

```lean
structure VIII11M.Fct {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W)
  (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop
number of parameters: 13
fields:
  VIII11M.Fct.clu : VIII11M.IsCl χ st m C
  VIII11M.Fct.vec : ∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), v ∈ A ↔ ∃ a ∈ C, v = VIII11M.cl χ st m a (y a)
  VIII11M.Fct.tw : ∀ a ∈ C, y (FUSSPL.shk χ st m 1 a) = FUSSPL.sgv (↑m) (y a)
  VIII11M.Fct.el : ∀ (s : ℤ),
      ∀ a ∈ VIII11M.Wn χ m C s, y a = ((F16.CoxeterSystem.geometricRepresentation cs) (f s)) (FUSSPL.lv χ a)
constructor:
  VIII11M.Fct.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W}
    {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (clu : VIII11M.IsCl χ st m C)
    (vec : ∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), v ∈ A ↔ ∃ a ∈ C, v = VIII11M.cl χ st m a (y a))
    (tw : ∀ a ∈ C, y (FUSSPL.shk χ st m 1 a) = FUSSPL.sgv (↑m) (y a))
    (el :
      ∀ (s : ℤ),
        ∀ a ∈ VIII11M.Wn χ m C s, y a = ((F16.CoxeterSystem.geometricRepresentation cs) (f s)) (FUSSPL.lv χ a)) :
    VIII11M.Fct χ st m C y f A
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`FUSSPL.sgv`](VERIFY-DEFINITIONS.md#def-fusspl-sgv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl).

<a id="def-viii11m-ml1"></a>
**`VIII11M.Ml1`** (line 509). Condition (ml1) of Lemma 11.6.

```lean
def VIII11M.Ml1 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) ↦
  ∀ a ∈ C, ∀ b ∈ D, ↑χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → VIII11M.bk χ a b = 0
```

Uses: [`VIII11M.bk`](VERIFY-DEFINITIONS.md#def-viii11m-bk), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-isg"></a>
**`VIII11M.IsG`** (line 868). `d_b = Σ_{a ∈ C, 0 ≤ t_b - t_a ≤ L - 1} G_ab d_a` for all lifts `b` of `D`.

```lean
def VIII11M.IsG : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) ↦
  ∀ b ∈ D, FUSSPL.dv χ b = ∑ a ∈ VIII11M.Wn χ m C (b.1 - VIII11M.Lp χ m + 1), G a b • FUSSPL.dv χ a
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-isk"></a>
**`VIII11M.IsK`** (line 872). `d_a = Σ_{b ∈ D, 0 ≤ t_b - t_a ≤ L - 1} K_ba d_b` for all lifts `a` of `C`.

```lean
def VIII11M.IsK : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (K : ℤ × B → ℤ × B → ℝ) ↦
  ∀ a ∈ C, FUSSPL.dv χ a = ∑ b ∈ VIII11M.Wn χ m D a.1, K b a • FUSSPL.dv χ b
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-tb"></a>
**`VIII11M.tb`** (line 983). `b̃ = Σ_a G_ab ã` in the space with the basis `ã`.

```lean
def VIII11M.tb : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → ℤ × B → ℤ × B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) ↦
  ∑ a ∈ VIII11M.Wn χ m C (b.1 - VIII11M.Lp χ m + 1), G a b • fun₀ | a => 1
```

Uses: [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-plof"></a>
**`VIII11M.PlOf`** (line 1052). `x = p a` is the place of the label `a`: `t_x = p(a)`, `l_x = ε(a) λ_a`.

```lean
def VIII11M.PlOf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) (x : ℤ × B) ↦
  FUSSPL.IsPl χ x ∧ x.1 = ↑(P1OF.pos χ m a) ∧ FUSSPL.lv χ x = VIII11M.eps χ m a • P1OF.lamL χ a
```

Uses: [`P1OF.lamL`](VERIFY-DEFINITIONS.md#def-p1of-laml), [`VIII11M.eps`](VERIFY-DEFINITIONS.md#def-viii11m-eps), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl).

<a id="def-viii11m-vtx"></a>
**`VIII11M.Vtx`** (line 1061). The set of all vertices `[x; y]`, `x` a place, `y ∈ W l_x`.

```lean
def VIII11M.Vtx : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {v : Set ((ℤ × B) × (B →₀ ℝ)) |
    ∃ (x : ℤ × B) (g : W),
      FUSSPL.IsPl χ x ∧ v = VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl).

<a id="def-viii11m-dn"></a>
**`VIII11M.dn`** (line 1294). `x[-1]`, at the time `t_x - h`.

```lean
def VIII11M.dn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) ↦
  (x.1 - ↑χ.order, st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-br"></a>
**`VIII11M.br`** (line 1297). 

```lean
def VIII11M.br : {B : Type} → ℤ × B → ℤ × B :=
fun {B : Type} (x : ℤ × B) ↦ (-x.1, x.2)
```

<a id="def-viii11m-rm"></a>
**`VIII11M.Rm`** (line 1299). `R [x; y] = [x[-1]; -y]`, on classes: the image of the class.

```lean
def VIII11M.Rm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (VIII11M.dn χ st q.1, -q.2)) '' v
```

Uses: [`VIII11M.dn`](VERIFY-DEFINITIONS-3.md#def-viii11m-dn), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-s1"></a>
**`VIII11M.S1`** (line 1302). `S_1 [x; y] = [x̄; y]`.

```lean
def VIII11M.S1 : {B : Type} → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B : Type} (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦ (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (VIII11M.br q.1, q.2)) '' v
```

Uses: [`VIII11M.br`](VERIFY-DEFINITIONS-3.md#def-viii11m-br).

<a id="def-viii11m-s2"></a>
**`VIII11M.S2`** (line 1305). `S_2 [x; y] = [x̄[1]; -y]`.

```lean
def VIII11M.S2 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (FUSSPL.up χ st (VIII11M.br q.1), -q.2)) '' v
```

Uses: [`FUSSPL.up`](VERIFY-DEFINITIONS-2.md#def-fusspl-up), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.br`](VERIFY-DEFINITIONS-3.md#def-viii11m-br).

<a id="def-viii11m-wa"></a>
**`VIII11M.Wa`** (line 1308). `w [x; y] = [x; w y]`.

```lean
def VIII11M.Wa : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (q.1, ((F16.CoxeterSystem.geometricRepresentation cs) w) q.2)) '' v
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-viii11m-th"></a>
**`VIII11M.Th`** (line 1531). The map of Lemma 11.4 (2): the vertex `(a, y)` goes to `[x; ε(a) y]`, `x = p a` the place of the label `a`.

```lean
def VIII11M.Th : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → ((B →₀ ℝ) × ℕ → ℤ × B) → FUSS.FussVtx B → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (p : (B →₀ ℝ) × ℕ → ℤ × B) (v : FUSS.FussVtx B) ↦
  VIII11M.cl χ st m (p (v.root, v.colour)) (VIII11M.eps χ m (v.root, v.colour) • v.pt)
```

Uses: [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`VIII11M.eps`](VERIFY-DEFINITIONS.md#def-viii11m-eps), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl).

<a id="def-viii11m-isfct"></a>
**`VIII11M.IsFct`** (line 1535). A facet of `CPF^(m)(W)`: a maximal face.

```lean
def VIII11M.IsFct : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (FUSS.FussVtx B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (f : Finset (FUSS.FussVtx B)) ↦
  f ∈ P1OF.cpfL cs χ m ∧ ∀ f' ∈ P1OF.cpfL cs χ m, f ⊆ f' → f' ⊆ f
```

Uses: [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx).

<a id="def-viii11m-isaut"></a>
**`VIII11M.IsAut`** (line 1543). `φ` is an automorphism of the complex on the classes: a bijection of the vertices such that a set of vertices is a facet if and only if its image is a facet.

```lean
def VIII11M.IsAut : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (φ : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ))) ↦
  Set.BijOn φ (VIII11M.Vtx χ st m) (VIII11M.Vtx χ st m) ∧
    ∀ A ⊆ VIII11M.Vtx χ st m, A ∈ VIII11M.Fcs χ st m ↔ φ '' A ∈ VIII11M.Fcs χ st m
```

Uses: [`VIII11M.Vtx`](VERIFY-DEFINITIONS-3.md#def-viii11m-vtx), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-lif"></a>
**`VIII11M.lif`** (line 1889). The lift of the `m`-label of `a` in the window `[s, s + L - 1]`.

```lean
def VIII11M.lif : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (s : ℤ) (a : ℤ × B) ↦
  FUSSPL.shk χ st m (-((a.1 - s) / VIII11M.Lp χ m)) a
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-enu"></a>
**`VIII11M.Enu`** (line 1892). `x` lists the `m`-labels of `C`, each once, each by one of its lifts.

```lean
def VIII11M.Enu : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → (B → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (x : B → ℤ × B) ↦
  (∀ (i : B), x i ∈ C) ∧ ∀ a ∈ C, ∃! i : B, VIII11M.SL χ st m (x i) a
```

Uses: [`VIII11M.SL`](VERIFY-DEFINITIONS.md#def-viii11m-sl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-eab"></a>
**`VIII11M.Eab`** (line 1895). `E_ab = t_b + 1 - t_a`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def VIII11M.Eab : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → ℤ × B → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (a b : ℤ × B) ↦
  b.1 + 1 - (VIII11M.lif χ st m (b.1 - VIII11M.Lp χ m + 1) a).1
```

Uses: [`VIII11M.lif`](VERIFY-DEFINITIONS-3.md#def-viii11m-lif), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-gm"></a>
**`VIII11M.Gm`** (line 1898). The matrix `(G_ab)`, `a ∈ C`, `b ∈ D` `m`-labels, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def VIII11M.Gm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (ℤ × B → ℤ × B → ℝ) → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (G : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) ↦
  Matrix.of fun (i j : B) ↦ G (VIII11M.lif χ st m ((y j).1 - VIII11M.Lp χ m + 1) (x i)) (y j)
```

Uses: [`VIII11M.lif`](VERIFY-DEFINITIONS-3.md#def-viii11m-lif), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-km"></a>
**`VIII11M.Km`** (line 1902). The matrix `(K_ba)`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def VIII11M.Km : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (ℤ × B → ℤ × B → ℝ) → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (K : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) ↦
  Matrix.of fun (j i : B) ↦ K (VIII11M.lif χ st m (x i).1 (y j)) (x i)
```

Uses: [`VIII11M.lif`](VERIFY-DEFINITIONS-3.md#def-viii11m-lif), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-cjl"></a>
**`VIII11M.cjL`** (line 2326). Complex conjugation on `V ⊗ ℂ = V × V`.

```lean
def VIII11M.cjL : (B : Type) → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) ↦ LinearMap.id.prodMap (-LinearMap.id)
```

<a id="def-viii11m-ze"></a>
**`VIII11M.ze`** (line 2329). Multiplication by `ζ = exp(πi/(mh + 2))` on `V ⊗ ℂ`.

```lean
def VIII11M.ze : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))
```

Uses: [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-issimp"></a>
**`VIII11M.IsSimp`** (line 2335). `T` is a simplicial cone of dimension `d`: it is spanned by `d` linearly independent vectors.

```lean
def VIII11M.IsSimp : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set E → ℕ → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (T : Set E) (d : ℕ) ↦
  ∃ (w : Fin d → E), LinearIndependent ℝ w ∧ T = ↑(Submodule.span NNReal (Set.range w))
```

<a id="def-viii11m-rf"></a>
**`VIII11M.rf`** (line 2569). The `2n` vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`, in the order of the lists `x` of the labels of `A` and `z` of the labels of `A'`.

```lean
def VIII11M.rf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → (B → ℤ × B) → (B → ℤ × B) → (ℤ × B → B →₀ ℝ) → (ℤ × B → B →₀ ℝ) → B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x z : B → ℤ × B) (y y' : ℤ × B → B →₀ ℝ) ↦
  Sum.elim (fun (i : B) ↦ VIII11M.rv χ m false (VIII11M.cl χ st m (x i) (y (x i)))) fun (j : B) ↦
    VIII11M.rv χ m true (VIII11M.cl χ st m (z j) (y' (z j)))
```

Uses: [`VIII11M.rv`](VERIFY-DEFINITIONS.md#def-viii11m-rv), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl).

<a id="def-viii11m-rl"></a>
**`VIII11M.Rl`** (line 3123). The relations `[w at s] = [sh w at s + L]` in `⊕_s 𝒱_s`; their span is the image of `sh - 1`.

```lean
def VIII11M.Rl : {K : Type} →
  [inst : AddCommGroup K] →
    [inst_1 : _root_.Module ℝ K] →
      (Cu : ℤ → Submodule ℝ K) → (K →ₗ[ℝ] K) → ℤ → Submodule ℝ (DirectSum ℤ fun (s : ℤ) ↦ ↥(Cu s)) :=
fun {K : Type} [AddCommGroup K] [_root_.Module ℝ K] (Cu : ℤ → Submodule ℝ K) (Sh : K →ₗ[ℝ] K) (L : ℤ) ↦
  Submodule.span ℝ
    {r : DirectSum ℤ fun (s : ℤ) ↦ ↥(Cu s) |
      ∃ (s : ℤ) (w : ↥(Cu s)) (w' : ↥(Cu (s + L))),
        ↑w' = Sh ↑w ∧
          r = (DirectSum.lof ℝ ℤ (fun (s : ℤ) ↦ ↥(Cu s)) (s + L)) w' - (DirectSum.lof ℝ ℤ (fun (s : ℤ) ↦ ↥(Cu s)) s) w}
```

<a id="def-viii11m-qo"></a>
**`VIII11M.Qo`** (line 3127). The quotient `𝒱` of `⊕_s 𝒱_s` by the image of `sh - 1`.

```lean
@[reducible] def VIII11M.Qo : {K : Type} →
  [inst : AddCommGroup K] → [inst_1 : _root_.Module ℝ K] → (ℤ → Submodule ℝ K) → (K →ₗ[ℝ] K) → ℤ → Type :=
fun {K : Type} [AddCommGroup K] [_root_.Module ℝ K] (Cu : ℤ → Submodule ℝ K) (Sh : K →ₗ[ℝ] K) (L : ℤ) ↦
  (DirectSum ℤ fun (s : ℤ) ↦ ↥(Cu s)) ⧸ VIII11M.Rl Cu Sh L
```

Uses: [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl).

<a id="def-viii11m-qc"></a>
**`VIII11M.qc`** (line 3130). The class in `𝒱` of `w ∈ 𝒱_s`.

```lean
def VIII11M.qc : {K : Type} →
  [inst : AddCommGroup K] →
    [inst_1 : _root_.Module ℝ K] →
      (Cu : ℤ → Submodule ℝ K) → (Sh : K →ₗ[ℝ] K) → (L s : ℤ) → ↥(Cu s) →ₗ[ℝ] VIII11M.Qo Cu Sh L :=
fun {K : Type} [AddCommGroup K] [_root_.Module ℝ K] (Cu : ℤ → Submodule ℝ K) (Sh : K →ₗ[ℝ] K) (L s : ℤ) ↦
  (VIII11M.Rl Cu Sh L).mkQ ∘ₗ DirectSum.lof ℝ ℤ (fun (s : ℤ) ↦ ↥(Cu s)) s
```

Uses: [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`VIII11M.Qo`](VERIFY-DEFINITIONS-3.md#def-viii11m-qo).

<a id="def-viii11m-shh"></a>
**`VIII11M.shH`** (line 3506). The shift `sh_m` on the real vector space with a basis indexed by the places: `sh_m ã = (sh_m a)~`.

```lean
def VIII11M.shH : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → (ℤ × B →₀ ℝ) →ₗ[ℝ] ℤ × B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  Finsupp.lmapDomain ℝ ℝ (FUSSPL.shk χ st m 1)
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-asp"></a>
**`VIII11M.Asp`** (line 3509). The sum of the spaces `A_t`, `t ∈ S`: the span of the `ã` with `a ∈ C` and `t_a ∈ S`.

```lean
def VIII11M.Asp : {B : Type} → Set (ℤ × B) → Set ℤ → Submodule ℝ (ℤ × B →₀ ℝ) :=
fun {B : Type} (C : Set (ℤ × B)) (S : Set ℤ) ↦ Submodule.span ℝ {v : ℤ × B →₀ ℝ | ∃ a ∈ C, a.1 ∈ S ∧ v = fun₀ | a => 1}
```

<a id="def-viii11m-bsp"></a>
**`VIII11M.Bsp`** (line 3512). The sum of the spaces `B_t`, `t ∈ S`: the span of the `b̃` with `b ∈ D` and `t_b ∈ S`.

```lean
def VIII11M.Bsp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Set ℤ → Submodule ℝ (ℤ × B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (S : Set ℤ) ↦
  Submodule.span ℝ {v : ℤ × B →₀ ℝ | ∃ b ∈ D, b.1 ∈ S ∧ v = VIII11M.tb χ m C G b}
```

Uses: [`VIII11M.tb`](VERIFY-DEFINITIONS-3.md#def-viii11m-tb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii11m-cut"></a>
**`VIII11M.Cut`** (line 3516). The cut space `𝒱_s = A_{<s} ∩ B_{≥s}`.

```lean
def VIII11M.Cut : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → ℤ → Submodule ℝ (ℤ × B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) ↦
  VIII11M.Asp C (Set.Iio s) ⊓ VIII11M.Bsp χ m C D G (Set.Ici s)
```

Uses: [`VIII11M.Bsp`](VERIFY-DEFINITIONS-3.md#def-viii11m-bsp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Asp`](VERIFY-DEFINITIONS-3.md#def-viii11m-asp).

<a id="def-viii11m-cutq"></a>
**`VIII11M.CutQ`** (line 3519). The space `𝒱`: the quotient of `⊕_s 𝒱_s` by the image of `sh_m - 1`.

```lean
@[reducible] def VIII11M.CutQ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Type :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) ↦
  VIII11M.Qo (VIII11M.Cut χ m C D G) (VIII11M.shH χ st m) (VIII11M.Lp χ m)
```

Uses: [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Qo`](VERIFY-DEFINITIONS-3.md#def-viii11m-qo), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut).

<a id="def-viii11m-cc"></a>
**`VIII11M.cc`** (line 3522). The class in `𝒱` of a vector of `𝒱_s`.

```lean
def VIII11M.cc : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (st : B → B) →
              (m : ℕ) →
                (C D : Set (ℤ × B)) →
                  (G : ℤ × B → ℤ × B → ℝ) → (s : ℤ) → ↥(VIII11M.Cut χ m C D G s) →ₗ[ℝ] VIII11M.CutQ χ st m C D G :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) ↦
  VIII11M.qc (VIII11M.Cut χ m C D G) (VIII11M.shH χ st m) (VIII11M.Lp χ m) s
```

Uses: [`VIII11M.qc`](VERIFY-DEFINITIONS-3.md#def-viii11m-qc), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut).

<a id="def-viii11m-ispr"></a>
**`VIII11M.IsPr`** (line 3525). `w'` is the projection of `w` to `𝒱_s` along `B_{<s} ⊕ A_{≥s}`.

```lean
def VIII11M.IsPr : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → ℤ → (ℤ × B →₀ ℝ) → (ℤ × B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) (w w' : ℤ × B →₀ ℝ) ↦
  w' ∈ VIII11M.Cut χ m C D G s ∧ w - w' ∈ VIII11M.Bsp χ m C D G (Set.Iio s) ⊔ VIII11M.Asp C (Set.Ici s)
```

Uses: [`VIII11M.Bsp`](VERIFY-DEFINITIONS-3.md#def-viii11m-bsp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Asp`](VERIFY-DEFINITIONS-3.md#def-viii11m-asp), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut).

<a id="def-viii11m-isupp"></a>
**`VIII11M.IsUpp`** (line 3529). `U` is the map `Up` on `𝒱`: on `𝒱_s` it is the projection to `𝒱_{s+1}`.

```lean
def VIII11M.IsUpp : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (st : B → B) →
              (m : ℕ) →
                (C D : Set (ℤ × B)) → (G : ℤ × B → ℤ × B → ℝ) → Module.End ℝ (VIII11M.CutQ χ st m C D G) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (U : Module.End ℝ (VIII11M.CutQ χ st m C D G)) ↦
  ∀ (s : ℤ) (w : ↥(VIII11M.Cut χ m C D G s)) (w' : ↥(VIII11M.Cut χ m C D G (s + 1))),
    VIII11M.IsPr χ m C D G (s + 1) ↑w ↑w' → U ((VIII11M.cc χ st m C D G s) w) = (VIII11M.cc χ st m C D G (s + 1)) w'
```

Uses: [`VIII11M.cc`](VERIFY-DEFINITIONS-3.md#def-viii11m-cc), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut), [`VIII11M.IsPr`](VERIFY-DEFINITIONS-3.md#def-viii11m-ispr).

<a id="def-viii11m-isdnn"></a>
**`VIII11M.IsDnn`** (line 3533). `D'` is the map `Dn` on `𝒱`: on `𝒱_s` it is the projection to `𝒱_{s-1}`.

```lean
def VIII11M.IsDnn : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          (χ : F16.Bicolouring cs) →
            (st : B → B) →
              (m : ℕ) →
                (C D : Set (ℤ × B)) → (G : ℤ × B → ℤ × B → ℝ) → Module.End ℝ (VIII11M.CutQ χ st m C D G) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)) ↦
  ∀ (s : ℤ) (w : ↥(VIII11M.Cut χ m C D G s)) (w' : ↥(VIII11M.Cut χ m C D G (s - 1))),
    VIII11M.IsPr χ m C D G (s - 1) ↑w ↑w' → D' ((VIII11M.cc χ st m C D G s) w) = (VIII11M.cc χ st m C D G (s - 1)) w'
```

Uses: [`VIII11M.cc`](VERIFY-DEFINITIONS-3.md#def-viii11m-cc), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut), [`VIII11M.IsPr`](VERIFY-DEFINITIONS-3.md#def-viii11m-ispr).

<a id="def-viii11m-s113"></a>
**`VIII11M.S113`** (line 3733). Lemma 11.3.

```lean
def VIII11M.S113 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (∃ (p : (B →₀ ℝ) × ℕ → ℤ × B),
      (∀ a ∈ FUSS.labelsM cs m,
          VIII11M.PlOf χ m a (p a) ∧
            (∀ (x : ℤ × B), VIII11M.PlOf χ m a x → x = p a) ∧
              (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FUSSPL.dv χ (p a)) = a.1 ∨
                ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FUSSPL.dv χ (p a)) = -a.1)) ∧
        Set.BijOn p ↑(FUSS.labelsM cs m) {x : ℤ × B | FUSSPL.IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ ↑m * ↑χ.order + 1} ∧
          (∀ (x : ℤ × B), FUSSPL.IsPl χ x → ∃! a : (B →₀ ℝ) × ℕ, a ∈ FUSS.labelsM cs m ∧ VIII11M.SL χ st m (p a) x) ∧
            ∀ a ∈ FUSS.labelsM cs m,
              ∀ a' ∈ FUSS.labelsM cs m, a ≠ a' → (P1OF.CompatP χ m a a' ↔ VIII11M.Cp χ st m (p a) (p a'))) ∧
    (∀ (Z : Set (ℤ × B)), VIII11M.IsPC χ st m Z → ∃ (C : Set (ℤ × B)), Z ⊆ C ∧ VIII11M.IsCl χ st m C) ∧
      (∀ (C : Set (ℤ × B)), VIII11M.IsCl χ st m C → ∃ (x : B → ℤ × B), VIII11M.Enu χ st m C x) ∧
        (∀ (x y : ℤ × B),
            FUSSPL.IsPl χ x →
              FUSSPL.IsPl χ y →
                0 ≤ y.1 →
                  y.1 ≤ x.1 →
                    x.1 ≤ ↑m * ↑χ.order + 1 →
                      VIII11M.bk χ y x = 0 → ∃ (C : Set (ℤ × B)), VIII11M.IsCl χ st m C ∧ x ∈ C ∧ y ∈ C) ∧
          ∀ (s : ℤ) (Z : Finset (ℤ × B)),
            (∀ z ∈ Z, FUSSPL.IsPl χ z ∧ s ≤ z.1 ∧ z.1 ≤ s + VIII11M.Lp χ m - 1) →
              (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → VIII11M.Cp χ st m x y) →
                (∀ (g : ℤ × B → ℝ),
                    ∀ a ∈ Z,
                      ((∀ z ∈ Z, a.1 < z.1 → g z = 0) →
                          g a = ((VIII11M.ip M) (∑ z ∈ Z, g z • FUSSPL.dv χ z)) (FUSSPL.lv χ a)) ∧
                        ((∀ z ∈ Z, z.1 < a.1 → g z = 0) →
                          g a = -((VIII11M.ip M) (∑ z ∈ Z, g z • FUSSPL.dv χ z)) (FUSSPL.lv χ (a.1 + 2, a.2)))) ∧
                  (LinearIndependent ℝ fun (z : ↥Z) ↦ FUSSPL.dv χ ↑z) ∧
                    LinearIndependent ℝ fun (z : ↥Z) ↦ FUSSPL.lv χ ↑z
```

Uses: [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Cp`](VERIFY-DEFINITIONS.md#def-viii11m-cp), [`VIII11M.bk`](VERIFY-DEFINITIONS.md#def-viii11m-bk), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.SL`](VERIFY-DEFINITIONS.md#def-viii11m-sl), [`VIII11M.ip`](VERIFY-DEFINITIONS.md#def-viii11m-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`VIII11M.IsPC`](VERIFY-DEFINITIONS.md#def-viii11m-ispc), [`FUSSPL.IsPl`](VERIFY-DEFINITIONS.md#def-fusspl-ispl), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`P1OF.CompatP`](VERIFY-DEFINITIONS.md#def-p1of-compatp), [`VIII11M.PlOf`](VERIFY-DEFINITIONS-3.md#def-viii11m-plof), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-s114"></a>
**`VIII11M.S114`** (line 3754). Lemma 11.4, with the statements on the vectors and the elements of a facet that follow it in the print.

```lean
def VIII11M.S114 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (∀ (x : ℤ × B) (y : B →₀ ℝ), VIII11M.cl χ st m (FUSSPL.shk χ st m 1 x) (FUSSPL.sgv (↑m) y) = VIII11M.cl χ st m x y) ∧
    (∀ (C : Set (ℤ × B)),
        VIII11M.IsCl χ st m C →
          ∀ (s : ℤ) (v : B →₀ ℝ),
            ((F16.CoxeterSystem.geometricRepresentation cs) (VIII11M.Cs χ C s)) v =
              v - ∑ i : B with (s, i) ∈ C, ((VIII11M.ip M) (FUSSPL.dv χ (s, i))) v • FUSSPL.dv χ (s, i)) ∧
      (∀ (C : Set (ℤ × B)),
          VIII11M.IsCl χ st m C →
            ∀ (g : W) (s : ℤ), VIII11M.fac χ st m C g s = VIII11M.fac χ st m C (g * VIII11M.Cs χ C s) (s + 1)) ∧
        (∀ (p : (B →₀ ℝ) × ℕ → ℤ × B),
            (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) →
              Set.BijOn (VIII11M.Th χ st m p) (↑(F16.verts (P1OF.cpfL cs χ m))) (VIII11M.Vtx χ st m) ∧
                (∀ (F : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                    (∃ (C : Set (ℤ × B)) (g : W), VIII11M.IsCl χ st m C ∧ F = VIII11M.fac χ st m C g 0) ↔
                      ∃ (f : Finset (FUSS.FussVtx B)), VIII11M.IsFct cs χ m f ∧ F = VIII11M.Th χ st m p '' ↑f) ∧
                  ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                    VIII11M.rv χ m false (VIII11M.Th χ st m p v) =
                        (ROTCM.rotL B (Real.pi * (↑m * ↑(P1OF.pos χ m (v.root, v.colour))) / (↑m * ↑χ.order + 2)))
                          (VIII11M.eps χ m (v.root, v.colour) • v.pt, 0) ∧
                      VIII11M.rv χ m true (VIII11M.Th χ st m p v) =
                        (VIII11M.ze χ m) (VIII11M.rv χ m false (VIII11M.Th χ st m p v))) ∧
          (∀ (x : ℤ × B) (y : B →₀ ℝ),
              VIII11M.rv χ m false (VIII11M.cl χ st m x y) =
                  (ROTCM.rotL B (Real.pi * (↑m * ↑x.1) / (↑m * ↑χ.order + 2))) (y, 0) ∧
                VIII11M.rv χ m true (VIII11M.cl χ st m x y) =
                  (ROTCM.rotL B (Real.pi * (↑m * ↑x.1 + 1) / (↑m * ↑χ.order + 2))) (y, 0)) ∧
            (∀ (C : Set (ℤ × B)),
                VIII11M.IsCl χ st m C → ∀ (g : W) (s : ℤ), VIII11M.fac χ st m C g s ∈ VIII11M.Fcs χ st m) ∧
              (∀ A ∈ VIII11M.Fcs χ st m,
                  ∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W), VIII11M.Fct χ st m C y f A) ∧
                ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                  VIII11M.Fct χ st m C y f A →
                    A ∈ VIII11M.Fcs χ st m ∧
                      (∀ (s : ℤ), f (s + 1) = f s * VIII11M.Cs χ C s) ∧
                        (∀ (s : ℤ), A = VIII11M.fac χ st m C (f s) s) ∧
                          ∀ (C' : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W),
                            VIII11M.Fct χ st m C' y' f' A → C = C' ∧ (∀ a ∈ C, y a = y' a) ∧ f = f'
```

Uses: [`VIII11M.Vtx`](VERIFY-DEFINITIONS-3.md#def-viii11m-vtx), [`VIII11M.Th`](VERIFY-DEFINITIONS-3.md#def-viii11m-th), [`FUSSPL.dv`](VERIFY-DEFINITIONS.md#def-fusspl-dv), [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`FUSS.FussVtx`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx), [`VIII11M.rv`](VERIFY-DEFINITIONS.md#def-viii11m-rv), [`ROTCM.rotL`](VERIFY-DEFINITIONS.md#def-rotcm-rotl), [`VIII11M.ze`](VERIFY-DEFINITIONS-3.md#def-viii11m-ze), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`P1OF.cpfL`](VERIFY-DEFINITIONS.md#def-p1of-cpfl), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.eps`](VERIFY-DEFINITIONS.md#def-viii11m-eps), [`VIII11M.ip`](VERIFY-DEFINITIONS.md#def-viii11m-ip), [`FUSSPL.sgv`](VERIFY-DEFINITIONS.md#def-fusspl-sgv), [`FUSS.FussVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Cs`](VERIFY-DEFINITIONS-3.md#def-viii11m-cs), [`P1OF.pos`](VERIFY-DEFINITIONS.md#def-p1of-pos), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl), [`FUSS.labelsM`](VERIFY-DEFINITIONS.md#def-fuss-labelsm), [`VIII11M.IsCl`](VERIFY-DEFINITIONS.md#def-viii11m-iscl), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`VIII11M.IsFct`](VERIFY-DEFINITIONS-3.md#def-viii11m-isfct), [`VIII11M.fac`](VERIFY-DEFINITIONS.md#def-viii11m-fac), [`VIII11M.PlOf`](VERIFY-DEFINITIONS-3.md#def-viii11m-plof), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-s116"></a>
**`VIII11M.S116`** (line 3777). Lemma 11.6, with the remark that `(A, A)` is linked.

```lean
def VIII11M.S116 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  (∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
      VIII11M.Fct χ st m C y f A → VIII11M.Linked χ st m A A) ∧
    ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
      (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
      VIII11M.Fct χ st m C y f A →
        VIII11M.Fct χ st m D y' f' A' →
          (VIII11M.Linked χ st m A A' ↔
              (∀ a ∈ C, ∀ b ∈ D, ↑χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → VIII11M.bk χ a b = 0) ∧
                ∀ b ∈ D,
                  y' b =
                    ((F16.CoxeterSystem.geometricRepresentation cs) (f (b.1 - VIII11M.Lp χ m + 1))) (FUSSPL.lv χ b)) ∧
            (VIII11M.Linked χ st m A A' →
              ∀ a ∈ C,
                ∀ b ∈ D,
                  (1 ≤ a.1 - b.1 → a.1 - b.1 ≤ VIII11M.Lp χ m - ↑χ.order - 1 → VIII11M.bk χ b a = 0) ∧
                    (0 ≤ b.1 - a.1 →
                        b.1 - a.1 ≤ VIII11M.Lp χ m - 1 →
                          ((VIII11M.ip M) (y a)) (y' b) = ((VIII11M.ip M) (FUSSPL.lv χ a)) (FUSSPL.lv χ b)) ∧
                      (1 ≤ a.1 - b.1 →
                        a.1 - b.1 ≤ VIII11M.Lp χ m →
                          ((VIII11M.ip M) (y a)) (y' b) =
                            ((VIII11M.ip M) (FUSSPL.lv χ a)) (FUSSPL.lv χ b) - VIII11M.bk χ b a))
```

Uses: [`VIII11M.bk`](VERIFY-DEFINITIONS.md#def-viii11m-bk), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.ip`](VERIFY-DEFINITIONS.md#def-viii11m-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY-DEFINITIONS.md#def-fusspl-lv), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-s117"></a>
**`VIII11M.S117`** (line 3789). Lemma 11.7, with the remarks on the matrices `(G_ab)` and `(K_ba)` that follow it in the print.

```lean
def VIII11M.S117 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
    (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
    VIII11M.Fct χ st m C y f A →
      VIII11M.Fct χ st m D y' f' A' →
        VIII11M.Linked χ st m A A' →
          (∃ (G : ℤ × B → ℤ × B → ℝ), VIII11M.IsG χ m C D G) ∧
            (∃ (K : ℤ × B → ℤ × B → ℝ), VIII11M.IsK χ m C D K) ∧
              ∀ (G K : ℤ × B → ℤ × B → ℝ),
                VIII11M.IsG χ m C D G →
                  VIII11M.IsK χ m C D K →
                    (∀ a ∈ C,
                        ∀ b ∈ D,
                          0 ≤ b.1 - a.1 →
                            b.1 - a.1 ≤ VIII11M.Lp χ m - 1 →
                              G a b ≠ 0 ∨ K b a ≠ 0 → 0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ ↑χ.order) ∧
                      (∀ b ∈ D, y' b = ∑ a ∈ VIII11M.Wn χ m C (b.1 - VIII11M.Lp χ m + 1), G a b • y a) ∧
                        (∀ a ∈ C, (fun₀ | a => 1) = ∑ b ∈ VIII11M.Wn χ m D a.1, K b a • VIII11M.tb χ m C G b) ∧
                          (LinearIndependent ℝ fun (b : ↑D) ↦ VIII11M.tb χ m C G ↑b) ∧
                            Submodule.span ℝ (Set.range fun (b : ↑D) ↦ VIII11M.tb χ m C G ↑b) =
                                Finsupp.supported ℝ ℝ C ∧
                              (∀ a ∈ C,
                                  ∀ b ∈ D,
                                    0 ≤ b.1 - a.1 →
                                      b.1 - a.1 ≤ VIII11M.Lp χ m - 1 →
                                        ∀ (k : ℤ),
                                          G (FUSSPL.shk χ st m k a) (FUSSPL.shk χ st m k b) = G a b ∧
                                            K (FUSSPL.shk χ st m k b) (FUSSPL.shk χ st m k a) = K b a) ∧
                                ∀ (x z : B → ℤ × B),
                                  VIII11M.Enu χ st m C x →
                                    VIII11M.Enu χ st m D z →
                                      VIII11M.Gm χ st m G x z * VIII11M.Km χ st m K x z = 1 ∧
                                        ∀ (i j : B),
                                          VIII11M.Gm χ st m G x z i j ≠ 0 ∨ VIII11M.Km χ st m K x z j i ≠ 0 →
                                            1 ≤ VIII11M.Eab χ st m (x i) (z j) ∧
                                              VIII11M.Eab χ st m (x i) (z j) ≤ ↑χ.order + 1
```

Uses: [`FUSSPL.shk`](VERIFY-DEFINITIONS.md#def-fusspl-shk), [`VIII11M.Km`](VERIFY-DEFINITIONS-3.md#def-viii11m-km), [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Wn`](VERIFY-DEFINITIONS.md#def-viii11m-wn), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.tb`](VERIFY-DEFINITIONS-3.md#def-viii11m-tb), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.IsK`](VERIFY-DEFINITIONS-3.md#def-viii11m-isk), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-s118"></a>
**`VIII11M.S118`** (line 3806). Proposition 11.8.

```lean
def VIII11M.S118 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (∀ (z : ℝ) (k : ℤ),
      z ≠ 0 → Polynomial.eval (z + z⁻¹) (Polynomial.Chebyshev.S ℝ (k - 1)) * (z - z⁻¹) = z ^ k - z ^ (-k)) ∧
    ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
      (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (G : ℤ × B → ℤ × B → ℝ)
      (x z : B → ℤ × B),
      VIII11M.Fct χ st m C y f A →
        VIII11M.Fct χ st m D y' f' A' →
          VIII11M.Linked χ st m A A' →
            VIII11M.IsG χ m C D G →
              VIII11M.Enu χ st m C x →
                VIII11M.Enu χ st m D z →
                  (∀ (s : ℤ), ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w : ℤ × B →₀ ℝ, VIII11M.IsPr χ m C D G s u w) ∧
                    Module.Finite ℝ (VIII11M.CutQ χ st m C D G) ∧
                      (∃! U : Module.End ℝ (VIII11M.CutQ χ st m C D G), VIII11M.IsUpp χ st m C D G U) ∧
                        (∃! D' : Module.End ℝ (VIII11M.CutQ χ st m C D G), VIII11M.IsDnn χ st m C D G D') ∧
                          ∀ (U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)),
                            VIII11M.IsUpp χ st m C D G U →
                              VIII11M.IsDnn χ st m C D G D' →
                                ∀ (q μ : ℝ),
                                  (Matrix.of fun (i j : B) ↦
                                        (Polynomial.eval μ
                                              (Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1)) +
                                            q *
                                              Polynomial.eval μ
                                                (Polynomial.Chebyshev.S ℝ (VIII11M.Eab χ st m (x i) (z j) - 1 - 1))) *
                                          VIII11M.Gm χ st m G x z i j).det =
                                    (VIII11M.Gm χ st m G x z).det * LinearMap.det ((μ + q) • 1 - U - D' - q • (U * D'))
```

Uses: [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.IsDnn`](VERIFY-DEFINITIONS-3.md#def-viii11m-isdnn), [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.shH`](VERIFY-DEFINITIONS-3.md#def-viii11m-shh), [`VIII11M.Rl`](VERIFY-DEFINITIONS-3.md#def-viii11m-rl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`VIII11M.CutQ`](VERIFY-DEFINITIONS-3.md#def-viii11m-cutq), [`VIII11M.Cut`](VERIFY-DEFINITIONS-3.md#def-viii11m-cut), [`VIII11M.IsPr`](VERIFY-DEFINITIONS-3.md#def-viii11m-ispr), [`VIII11M.IsUpp`](VERIFY-DEFINITIONS-3.md#def-viii11m-isupp).

<a id="def-viii11m-s1116"></a>
**`VIII11M.S1116`** (line 3820). Theorem 11.16.

```lean
def VIII11M.S1116 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
    (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (G : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B),
    VIII11M.Fct χ st m C y f A →
      VIII11M.Fct χ st m D y' f' A' →
        VIII11M.Linked χ st m A A' →
          VIII11M.IsG χ m C D G →
            VIII11M.Enu χ st m C x →
              VIII11M.Enu χ st m D z →
                (Matrix.of fun (i j : B) ↦
                        Real.sin
                            ((↑m * (↑(VIII11M.Eab χ st m (x i) (z j)) - 1) + 1) * (Real.pi / (↑m * ↑χ.order + 2))) *
                          VIII11M.Gm χ st m G x z i j).det ≠
                    0 ∧
                  SignType.sign
                      (Matrix.of fun (i j : B) ↦
                          Real.sin
                              ((↑m * (↑(VIII11M.Eab χ st m (x i) (z j)) - 1) + 1) * (Real.pi / (↑m * ↑χ.order + 2))) *
                            VIII11M.Gm χ st m G x z i j).det =
                    SignType.sign (VIII11M.Gm χ st m G x z).det
```

Uses: [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Eab`](VERIFY-DEFINITIONS-3.md#def-viii11m-eab), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-s1117"></a>
**`VIII11M.S1117`** (line 3827). Corollary 11.17.

```lean
def VIII11M.S1117 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
      (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x z : B → ℤ × B),
      VIII11M.Fct χ st m C y f A →
        VIII11M.Fct χ st m D y' f' A' →
          VIII11M.Linked χ st m A A' →
            VIII11M.Enu χ st m C x →
              VIII11M.Enu χ st m D z →
                LinearIndependent ℝ (VIII11M.rf χ st m x z y y') ∧
                  Submodule.span ℝ (Set.range (VIII11M.rf χ st m x z y y')) = ⊤) ∧
    ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x : B → ℤ × B),
      VIII11M.Fct χ st m C y f A →
        VIII11M.Enu χ st m C x →
          ∀ (e : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ))),
            ∃ (σ : SignType),
              σ ≠ 0 ∧
                ∀ (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ))))
                  (z : B → ℤ × B) (G : ℤ × B → ℤ × B → ℝ),
                  VIII11M.Fct χ st m D y' f' A' →
                    VIII11M.Linked χ st m A A' →
                      VIII11M.Enu χ st m D z →
                        VIII11M.IsG χ m C D G →
                          SignType.sign (e.det (VIII11M.rf χ st m x z y y')) =
                            σ * SignType.sign (VIII11M.Gm χ st m G x z).det
```

Uses: [`VIII11M.Enu`](VERIFY-DEFINITIONS-3.md#def-viii11m-enu), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.Gm`](VERIFY-DEFINITIONS-3.md#def-viii11m-gm), [`VIII11M.IsG`](VERIFY-DEFINITIONS-3.md#def-viii11m-isg), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct), [`VIII11M.rf`](VERIFY-DEFINITIONS-3.md#def-viii11m-rf).

<a id="def-viii11m-s1118"></a>
**`VIII11M.S1118`** (line 3835). Definition 11.18: the cones `τ(A, A')` are simplicial of dimension `2n`, and `Fan_m` consists of these cones and of their faces.

```lean
def VIII11M.S1118 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  (∀ A ∈ VIII11M.Fcs χ st m,
      ∀ A' ∈ VIII11M.Fcs χ st m,
        VIII11M.Linked χ st m A A' →
          VIII11M.IsSimp (↑(VIII11M.tau χ m A A')) (2 * Fintype.card B) ∧
            ↑(VIII11M.tau χ m A A') ∈ VIII11M.Fanm χ st m) ∧
    ∀ (F : Set ((B →₀ ℝ) × (B →₀ ℝ))),
      F ∈ VIII11M.Fanm χ st m ↔
        ∃ A ∈ VIII11M.Fcs χ st m,
          ∃ A' ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A' ∧ ∃ S ⊆ A, ∃ S' ⊆ A', F = ↑(VIII11M.tau χ m S S')
```

Uses: [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.tau`](VERIFY-DEFINITIONS.md#def-viii11m-tau), [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsSimp`](VERIFY-DEFINITIONS-3.md#def-viii11m-issimp).

<a id="def-viii11m-s1119"></a>
**`VIII11M.S1119`** (line 3840). Lemma 11.19.

```lean
def VIII11M.S1119 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  (∀ (x : ℤ × B) (y : B →₀ ℝ),
      VIII11M.Rm χ st (VIII11M.cl χ st m x y) = VIII11M.cl χ st m (VIII11M.dn χ st x) (-y) ∧
        VIII11M.S1 (VIII11M.cl χ st m x y) = VIII11M.cl χ st m (VIII11M.br x) y ∧
          VIII11M.S2 χ st (VIII11M.cl χ st m x y) = VIII11M.cl χ st m (FUSSPL.up χ st (VIII11M.br x)) (-y) ∧
            ∀ (w : W),
              VIII11M.Wa cs w (VIII11M.cl χ st m x y) =
                VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) w) y)) ∧
    VIII11M.IsAut χ st m (VIII11M.Rm χ st) ∧
      VIII11M.IsAut χ st m VIII11M.S1 ∧
        VIII11M.IsAut χ st m (VIII11M.S2 χ st) ∧
          (∀ (w : W),
              ∀ v ∈ VIII11M.Vtx χ st m,
                VIII11M.Rm χ st (VIII11M.Wa cs w v) = VIII11M.Wa cs w (VIII11M.Rm χ st v) ∧
                  VIII11M.S1 (VIII11M.Wa cs w v) = VIII11M.Wa cs w (VIII11M.S1 v) ∧
                    VIII11M.S2 χ st (VIII11M.Wa cs w v) = VIII11M.Wa cs w (VIII11M.S2 χ st v)) ∧
            (∀ v ∈ VIII11M.Vtx χ st m,
                VIII11M.S1 (VIII11M.S1 v) = v ∧
                  VIII11M.Rm χ st (VIII11M.S2 χ st v) = VIII11M.S1 v ∧
                    VIII11M.Rm χ st (VIII11M.S1 (VIII11M.Rm χ st (VIII11M.S1 v))) = v ∧
                      (VIII11M.Rm χ st)^[m * χ.order + 2] v = v) ∧
              (∀ v ∈ VIII11M.Vtx χ st m,
                  (VIII11M.ze χ m) (VIII11M.rv χ m false v) = VIII11M.rv χ m true v ∧
                    (VIII11M.ze χ m) (VIII11M.rv χ m true v) = VIII11M.rv χ m false (VIII11M.Rm χ st v) ∧
                      (VIII11M.cjL B) (VIII11M.rv χ m false v) = VIII11M.rv χ m false (VIII11M.S1 v) ∧
                        (VIII11M.cjL B) (VIII11M.rv χ m true v) = VIII11M.rv χ m true (VIII11M.S2 χ st v)) ∧
                (∀ (v v' : Set ((ℤ × B) × (B →₀ ℝ))),
                    VIII11M.LkV χ st m v v' →
                      (∀ (w : W), VIII11M.LkV χ st m (VIII11M.Wa cs w v) (VIII11M.Wa cs w v')) ∧
                        VIII11M.LkV χ st m (VIII11M.Rm χ st v') v ∧
                          VIII11M.LkV χ st m (VIII11M.S1 v) (VIII11M.S2 χ st v')) ∧
                  (∀ (w : W),
                      Set.BijOn (fun (T : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑(FUSSRAY.wL cs w) '' T) (VIII11M.Cns χ st m)
                        (VIII11M.Cns χ st m)) ∧
                    Set.BijOn (fun (T : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑(VIII11M.ze χ m) '' T) (VIII11M.Cns χ st m)
                        (VIII11M.Cns χ st m) ∧
                      Set.BijOn (fun (T : Set ((B →₀ ℝ) × (B →₀ ℝ))) ↦ ⇑(VIII11M.cjL B) '' T) (VIII11M.Cns χ st m)
                          (VIII11M.Cns χ st m) ∧
                        ∀ A ∈ VIII11M.Fcs χ st m,
                          ∀ A' ∈ VIII11M.Fcs χ st m,
                            VIII11M.Linked χ st m A A' →
                              VIII11M.Rm χ st '' A' ∈ VIII11M.Fcs χ st m ∧
                                VIII11M.Linked χ st m (VIII11M.Rm χ st '' A') A ∧
                                  ⇑(VIII11M.ze χ m) '' ↑(VIII11M.tau χ m A A') =
                                    ↑(VIII11M.tau χ m (VIII11M.Rm χ st '' A') A)
```

Uses: [`VIII11M.Vtx`](VERIFY-DEFINITIONS-3.md#def-viii11m-vtx), [`VIII11M.cjL`](VERIFY-DEFINITIONS-3.md#def-viii11m-cjl), [`VIII11M.rv`](VERIFY-DEFINITIONS.md#def-viii11m-rv), [`VIII11M.dn`](VERIFY-DEFINITIONS-3.md#def-viii11m-dn), [`VIII11M.S1`](VERIFY-DEFINITIONS-3.md#def-viii11m-s1), [`VIII11M.ze`](VERIFY-DEFINITIONS-3.md#def-viii11m-ze), [`FUSSPL.up`](VERIFY-DEFINITIONS-2.md#def-fusspl-up), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`VIII11M.Rm`](VERIFY-DEFINITIONS-3.md#def-viii11m-rm), [`VIII11M.tau`](VERIFY-DEFINITIONS.md#def-viii11m-tau), [`VIII11M.IsAut`](VERIFY-DEFINITIONS-3.md#def-viii11m-isaut), [`FUSSRAY.wL`](VERIFY-DEFINITIONS.md#def-fussray-wl), [`VIII11M.S2`](VERIFY-DEFINITIONS-3.md#def-viii11m-s2), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.br`](VERIFY-DEFINITIONS-3.md#def-viii11m-br), [`VIII11M.LkV`](VERIFY-DEFINITIONS.md#def-viii11m-lkv), [`VIII11M.cl`](VERIFY-DEFINITIONS.md#def-viii11m-cl), [`VIII11M.Wa`](VERIFY-DEFINITIONS-3.md#def-viii11m-wa), [`VIII11M.Cns`](VERIFY-DEFINITIONS.md#def-viii11m-cns), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii11m-s1121"></a>
**`VIII11M.S1121`** (line 3860). Lemma 11.21.

```lean
def VIII11M.S1121 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D : Set (ℤ × B))
    (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (K : ℤ × B → ℤ × B → ℝ),
    VIII11M.Fct χ st m C y f A →
      VIII11M.Fct χ st m D y' f' A' →
        VIII11M.Linked χ st m A A' →
          VIII11M.IsK χ m C D K →
            ∀ b ∈ D,
              (∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → 0 ≤ K b a) ∨
                ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → K b a ≤ 0
```

Uses: [`VIII11M.Lp`](VERIFY-DEFINITIONS.md#def-viii11m-lp), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII11M.IsK`](VERIFY-DEFINITIONS-3.md#def-viii11m-isk), [`VIII11M.Fct`](VERIFY-DEFINITIONS-3.md#def-viii11m-fct).

<a id="def-viii11m-s1123"></a>
**`VIII11M.S1123`** (line 3865). Proposition 11.23.

```lean
def VIII11M.S1123 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  ∀ A ∈ VIII11M.Fcs χ st m,
    ∀ A' ∈ VIII11M.Fcs χ st m,
      VIII11M.Linked χ st m A A' →
        A.Finite ∧
          A'.Finite ∧
            ∀ (lam mu : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
              (∀ v ∈ A, 0 ≤ lam v) →
                (∀ v ∈ A', 0 ≤ mu v) →
                  (∑ᶠ (v : Set ((ℤ × B) × (B →₀ ℝ))) (_ : v ∈ A), lam v • VIII11M.rv χ m false v +
                          ∑ᶠ (v : Set ((ℤ × B) × (B →₀ ℝ))) (_ : v ∈ A'), mu v • VIII11M.rv χ m true v).2 =
                      0 →
                    (∀ v ∈ A, 0 < lam v → (VIII11M.rv χ m false v).2 = 0) ∧
                      ∀ v ∈ A', 0 < mu v → (VIII11M.rv χ m true v).2 = 0
```

Uses: [`VIII11M.rv`](VERIFY-DEFINITIONS.md#def-viii11m-rv), [`VIII11M.Fcs`](VERIFY-DEFINITIONS.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY-DEFINITIONS.md#def-viii11m-linked), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

## File `Library/Steps/Viii1step.lean`

<a id="def-viii1step-islift"></a>
**`VIII1STEP.IsLift`** (line 28). The place `x = (t, i)` is a lift of the label `b`: for some `m`, `x` has the time of the lift number `m` of `b` and `c_0 d_x = (-c_1 c_0)^m b`.

```lean
def VIII1STEP.IsLift : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) (x : ℤ × B) ↦
  FANPLACE.Pl χ x ∧
    ∃ (m : ℤ),
      x.1 = FANCHAR.time χ b m ∧
        FANPLACE.dd χ x = ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANCHAR.lft χ m b)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FANCHAR.time`](VERIFY-DEFINITIONS.md#def-fanchar-time), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod).

<a id="def-viii1step-ys"></a>
**`VIII1STEP.yS`** (line 33). `y^s_C(b)` for the expansion `d_b = ∑_{a ∈ Z} G_a d_a`: the sum of `G_a l_a` over `t_a ≥ s` and of `G_a γ l_a` over `t_a < s`.

```lean
def VIII1STEP.yS : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ → Finset (ℤ × B) → (ℤ × B → ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (s : ℤ) (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ) ↦
  ∑ a ∈ Z with s ≤ a.1, G a • FANPLACE.ll χ ω a +
    ∑ a ∈ Z with a.1 < s, G a • ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.ll χ ω a)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii1step-isexp"></a>
**`VIII1STEP.IsExp`** (line 38). The expansion of `d_b` in the lifts of the cluster `C` (listed by `a`) in `[t_b - h, t_b + 1]`.

```lean
def VIII1STEP.IsExp : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → Finset (ℤ × B) → (ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (b : ℤ × B) (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ) ↦
  (∀ x ∈ Z, FANCONE.Lif χ a x ∧ b.1 - ↑χ.order ≤ x.1 ∧ x.1 ≤ b.1 + 1) ∧ FANPLACE.dd χ b = ∑ x ∈ Z, G x • FANPLACE.dd χ x
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-shp"></a>
**`VIII1STEP.shP`** (line 42). The shift `sh (t, i) = (t + h + 2, i*)`.

```lean
def VIII1STEP.shP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  (x.1 + (↑χ.order + 2), F16.opp cs Set.univ x.2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.opp`](VERIFY-DEFINITIONS-2.md#def-f16-opp), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-istl"></a>
**`VIII1STEP.IsTl`** (line 45). `v` is the element `~b` of the free vector space on the lifts of the cluster `C` (listed by `a`): `v = ∑ G_a ~a`, where `d_b = ∑ G_a d_a` over the lifts `a` of `C` in `[t_b - h, t_b + 1]`.

```lean
def VIII1STEP.IsTl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → (ℤ × B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (b : ℤ × B) (v : ℤ × B →₀ ℝ) ↦
  (∀ x ∈ v.support, FANCONE.Lif χ a x ∧ b.1 - ↑χ.order ≤ x.1 ∧ x.1 ≤ b.1 + 1) ∧
    FANPLACE.dd χ b = v.sum fun (x : ℤ × B) (r : ℝ) ↦ r • FANPLACE.dd χ x
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-isflipexp"></a>
**`VIII1STEP.IsFlipExp`** (line 50). `d_y = ∑ v_z d_z` over `z = x` and over the lifts `z` of the labels `b e`, `e ≠ i`, with `t_x ≤ t_z ≤ t_y`.

```lean
def VIII1STEP.IsFlipExp : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → B → ℤ × B → ℤ × B → (ℤ × B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B → B →₀ ℝ) (i : B) (x y : ℤ × B) (v : ℤ × B →₀ ℝ) ↦
  (∀ z ∈ v.support, z = x ∨ (∃ (e : B), e ≠ i ∧ VIII1STEP.IsLift χ (b e) z) ∧ x.1 ≤ z.1 ∧ z.1 ≤ y.1) ∧
    FANPLACE.dd χ y = v.sum fun (z : ℤ × B) (r : ℝ) ↦ r • FANPLACE.dd χ z
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift).

<a id="def-viii1step-clp"></a>
**`VIII1STEP.clP`** (line 54). The class `[x; y]` as a vertex of the library: with `t_x = t_0 + m (h + 2)`, `0 ≤ t_0 ≤ h + 1`, it is the root of the place `sh^{-m} x` (in the frame `c_0`) and the point `(-1)^m y`.

```lean
def VIII1STEP.clP : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → (B →₀ ℝ) → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) (y : B →₀ ℝ) ↦
  {
    root :=
      FANCHAR.lft χ (-(x.1 / (↑χ.order + 2)))
        (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FANPLACE.dd χ x)),
    pt := (-1) ^ (x.1 / (↑χ.order + 2)) • y }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANCHAR.lft`](VERIFY-DEFINITIONS.md#def-fanchar-lft), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-prod), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-inorb"></a>
**`VIII1STEP.InOrb`** (line 59). `y` is in the orbit `W l_x`.

```lean
def VIII1STEP.InOrb : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x : ℤ × B) (y : B →₀ ℝ) ↦
  ∃ (g : W), y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FANPLACE.ll χ ω x)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii1step-l58"></a>
**`VIII1STEP.L58`** (line 62). Lemma 5.8. The pairs `(x; y)`, `x` a place and `y ∈ W l_x`, have the classes `[x; y]`; they are the vertices of `CPF(W)`, and two pairs have the same class exactly if they differ by a power of the shift.

```lean
def VIII1STEP.L58 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  (∀ (v : F16.CPFVtx B),
      v ∈ F16.verts (F16.cpf cs χ) ↔
        ∃ (x : ℤ × B) (y : B →₀ ℝ), FANPLACE.Pl χ x ∧ VIII1STEP.InOrb χ ω x y ∧ v = VIII1STEP.clP χ x y) ∧
    (∀ (x x' : ℤ × B) (y y' : B →₀ ℝ),
        FANPLACE.Pl χ x →
          FANPLACE.Pl χ x' →
            VIII1STEP.InOrb χ ω x y →
              VIII1STEP.InOrb χ ω x' y' →
                (VIII1STEP.clP χ x y = VIII1STEP.clP χ x' y' ↔
                  ∃ (k : ℤ), x' = FTCOX.sg cs χ.order k x ∧ y' = (-1) ^ k • y)) ∧
      (∀ (t : ℤ) (i : B) (y : B →₀ ℝ),
          FANPLACE.Pl χ (t, i) →
            VIII1STEP.InOrb χ ω (t, i) y →
              (FANPLACE.Pl χ (t + 2, i) ∧
                  VIII1STEP.InOrb χ ω (t + 2, i) y ∧
                    F16.Rx χ (VIII1STEP.clP χ (t, i) y) = VIII1STEP.clP χ (t + 2, i) y) ∧
                (FANPLACE.Pl χ (-t, i) ∧
                    VIII1STEP.InOrb χ ω (-t, i) y ∧ F16.Sx χ (VIII1STEP.clP χ (t, i) y) = VIII1STEP.clP χ (-t, i) y) ∧
                  FANPLACE.Pl χ (-t - 2, i) ∧
                    VIII1STEP.InOrb χ ω (-t - 2, i) y ∧
                      F16.SRx χ (VIII1STEP.clP χ (t, i) y) = VIII1STEP.clP χ (-t - 2, i) y) ∧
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

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`FANRS.IsAut`](VERIFY-DEFINITIONS-2.md#def-fanrs-isaut), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`F16.SRx`](VERIFY-DEFINITIONS.md#def-f16-srx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`VIII1STEP.clP`](VERIFY-DEFINITIONS-3.md#def-viii1step-clp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`VIII1STEP.InOrb`](VERIFY-DEFINITIONS-3.md#def-viii1step-inorb), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-walkw"></a>
**`VIII1STEP.walkW`** (line 82). `C (s + n - 1) ...`.

```lean
def VIII1STEP.walkW : {W : Type} → [Group W] → (ℤ → W) → ℤ → ℕ → W :=
fun {W : Type} [Group W] (C : ℤ → W) (s : ℤ) (x : ℕ) ↦ Nat.brecOn x (VIII1STEP.walkW._f C s)
```

<a id="def-viii1step-iscs"></a>
**`VIII1STEP.IsCs`** (line 87). `C` is the family of the products `C_s` of the reflections in the roots `d_a`, for the lifts `a ∈ C` with `t_a = s`, in any order.

```lean
def VIII1STEP.IsCs : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → (ℤ → W) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (C : ℤ → W) ↦
  ∀ (s : ℤ) (L : List (ℤ × B)),
    L.Nodup →
      (∀ (x : ℤ × B), x ∈ L ↔ FANCONE.Lif χ a x ∧ x.1 = s) →
        C s = (List.map (fun (x : ℤ × B) ↦ F16.rootRefl cs (FANPLACE.dd χ x)) L).prod
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii1step-l31"></a>
**`VIII1STEP.L31`** (line 91). Lemma 3.1 with `C_s` as the product of the reflections in the roots `d_a`, `a ∈ C`, `t_a = s`.

```lean
def VIII1STEP.L31 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  ∀ (a : B → B →₀ ℝ),
    FANCHAR.Lists χ a →
      (∀ (x y : ℤ × B),
          FANCONE.Lif χ a x →
            FANCONE.Lif χ a y → x.1 = y.1 → x ≠ y → FANPLACE.ip M (FANPLACE.dd χ x) (FANPLACE.dd χ y) = 0) ∧
        (∀ (s : ℤ), {x : ℤ × B | FANCONE.Lif χ a x ∧ x.1 = s}.Finite) ∧
          (∃! C : ℤ → W, VIII1STEP.IsCs cs χ a C) ∧
            ∀ (C : ℤ → W),
              VIII1STEP.IsCs cs χ a C →
                (∀ (s : ℤ), C s * C s = 1) ∧
                  (∀ (s : ℤ) (n : ℕ) (x : ℤ × B),
                      ↑n ≤ ↑χ.order + 2 →
                        FANCONE.Lif χ a x →
                          s ≤ x.1 →
                            x.1 ≤ s + ↑χ.order + 1 →
                              ((F16.CoxeterSystem.geometricRepresentation cs) (VIII1STEP.walkW C s n))
                                  (FANPLACE.ll χ ω x) =
                                if s + ↑n ≤ x.1 then FANPLACE.ll χ ω x
                                else
                                  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ))
                                    (FANPLACE.ll χ ω x)) ∧
                    ∀ (s : ℤ), VIII1STEP.walkW C s (χ.order + 2) = FANPLACE.gam χ
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.IsCs`](VERIFY-DEFINITIONS-3.md#def-viii1step-iscs), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`VIII1STEP.walkW`](VERIFY-DEFINITIONS-3.md#def-viii1step-walkw), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-l35"></a>
**`VIII1STEP.L35`** (line 103). Lemma 3.5 for two compatible labels or one label: `C` is any cluster (listed by `a`), `b` and `b'` are places in `[s, s + h + 1]`, lifts of the labels `β` and `β'`.

```lean
def VIII1STEP.L35 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  ∀ (a : B → B →₀ ℝ),
    FANCHAR.Lists χ a →
      (∀ (b : ℤ × B), FANPLACE.Pl χ b → ∃ (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ), VIII1STEP.IsExp χ a b Z G) ∧
        ∀ β ∈ F16.aPos cs,
          ∀ β' ∈ F16.aPos cs,
            β = β' ∨ F16.Compat χ β β' →
              ∀ (s : ℤ) (b b' : ℤ × B),
                VIII1STEP.IsLift χ β b →
                  VIII1STEP.IsLift χ β' b' →
                    s ≤ b.1 →
                      b.1 ≤ s + ↑χ.order + 1 →
                        s ≤ b'.1 →
                          b'.1 ≤ s + ↑χ.order + 1 →
                            ∀ (Z Z' : Finset (ℤ × B)) (G G' : ℤ × B → ℝ),
                              VIII1STEP.IsExp χ a b Z G →
                                VIII1STEP.IsExp χ a b' Z' G' →
                                  FANPLACE.ip M (VIII1STEP.yS χ ω s Z G) (VIII1STEP.yS χ ω s Z' G') =
                                    FANPLACE.ip M (FANPLACE.ll χ ω b) (FANPLACE.ll χ ω b')
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`VIII1STEP.IsExp`](VERIFY-DEFINITIONS-3.md#def-viii1step-isexp), [`VIII1STEP.yS`](VERIFY-DEFINITIONS-3.md#def-viii1step-ys), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-l313"></a>
**`VIII1STEP.L313`** (line 112). Proposition 3.13 with Lemma 3.12: the expansions are unique, their first coefficients are negative, and one of the two equations holds in the free vector space on the lifts of `C`.

```lean
def VIII1STEP.L313 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∀ (a : B → B →₀ ℝ), FANCHAR.Lists χ a → ∀ (b : ℤ × B), FANPLACE.Pl χ b → ∃! v : ℤ × B →₀ ℝ, VIII1STEP.IsTl χ a b v) ∧
    ∀ (b b' : B → B →₀ ℝ) (i : B),
      FANCHAR.Lists χ b →
        FANCHAR.Lists χ b' →
          (∀ (e : B), e ≠ i → b e = b' e) →
            b i ≠ b' i →
              ∀ (x x' : ℤ × B),
                VIII1STEP.IsLift χ (b i) x →
                  VIII1STEP.IsLift χ (b' i) x' →
                    x.1 ≤ x'.1 →
                      x'.1 < x.1 + (↑χ.order + 2) →
                        (2 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ ↑χ.order) ∧
                          VIII1STEP.IsLift χ (b i) (VIII1STEP.shP χ x) ∧
                            (∃! m : ℤ × B →₀ ℝ, VIII1STEP.IsFlipExp χ b i x x' m) ∧
                              (∃! m' : ℤ × B →₀ ℝ, VIII1STEP.IsFlipExp χ b' i x' (VIII1STEP.shP χ x) m') ∧
                                ∀ (m m' : ℤ × B →₀ ℝ),
                                  VIII1STEP.IsFlipExp χ b i x x' m →
                                    VIII1STEP.IsFlipExp χ b' i x' (VIII1STEP.shP χ x) m' →
                                      m x < 0 ∧
                                        m' x' < 0 ∧
                                          ∀ (a : B → B →₀ ℝ),
                                            FANCHAR.Lists χ a →
                                              ∀ (T : ℤ × B → ℤ × B →₀ ℝ),
                                                (∀ (y : ℤ × B),
                                                    FANCONE.Lif χ b y ∨ FANCONE.Lif χ b' y →
                                                      VIII1STEP.IsTl χ a y (T y)) →
                                                  (T x' = m.sum fun (y : ℤ × B) (r : ℝ) ↦ r • T y) ∨
                                                    T (VIII1STEP.shP χ x) = m'.sum fun (y : ℤ × B) (r : ℝ) ↦ r • T y
```

Uses: [`FANCONE.Lif`](VERIFY-DEFINITIONS-2.md#def-fancone-lif), [`VIII1STEP.IsTl`](VERIFY-DEFINITIONS-3.md#def-viii1step-istl), [`VIII1STEP.shP`](VERIFY-DEFINITIONS-3.md#def-viii1step-shp), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`VIII1STEP.IsFlipExp`](VERIFY-DEFINITIONS-3.md#def-viii1step-isflipexp), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-vs"></a>
**`VIII1STEP.VS`** (line 129). The vertices of a complex, as a type.

```lean
@[reducible] def VIII1STEP.VS : {V : Type} → [LinearOrder V] → Finset (Finset V) → Type :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) ↦ ↥(F16.verts Δ)
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts).

<a id="def-viii1step-isautp"></a>
**`VIII1STEP.IsAutP`** (line 132). `θ` is an automorphism of the complex `Δ`: a set of vertices is a face if and only if its image is a face.

```lean
def VIII1STEP.IsAutP : {V : Type} →
  [inst : LinearOrder V] → (Δ : Finset (Finset V)) → Equiv.Perm (VIII1STEP.VS Δ) → Prop :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (θ : Equiv.Perm (VIII1STEP.VS Δ)) ↦
  ∀ (s : Finset (VIII1STEP.VS Δ)),
    Finset.image Subtype.val s ∈ Δ ↔ Finset.image (fun (v : VIII1STEP.VS Δ) ↦ ↑(θ v)) s ∈ Δ
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs).

<a id="def-viii1step-orbg"></a>
**`VIII1STEP.OrbG`** (line 137). The orbit complex of a group `Θ` of permutations of the vertices of `Δ`: its vertices are the orbits of `Θ` on the vertices of `Δ` that are faces of `Δ`, and a set of such orbits is a face if and only if its union is a face of `Δ`.

```lean
def VIII1STEP.OrbG : {V : Type} →
  [inst : LinearOrder V] →
    (Δ : Finset (Finset V)) → Subgroup (Equiv.Perm (VIII1STEP.VS Δ)) → Finset (Finset (F16.AtomOf V)) :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (Θ : Subgroup (Equiv.Perm (VIII1STEP.VS Δ))) ↦
  {A ∈
      (Finset.map (F16.AtomOf.emb V)
          ({O ∈ Δ | ∃ (v : VIII1STEP.VS Δ), ∀ (u : V), u ∈ O ↔ ∃ θ ∈ Θ, ↑(θ v) = u})).powerset |
    A.biUnion F16.AtomOf.val ∈ Δ}
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.AtomOf.emb`](VERIFY-DEFINITIONS.md#def-f16-atomof-emb).

<a id="def-viii1step-permof"></a>
**`VIII1STEP.permOf`** (line 143). The permutation of the vertices of `Δ` that a vertex map `f` induces (the identity if `f` is not a bijection of the vertex set).

```lean
def VIII1STEP.permOf : {V : Type} →
  [inst : LinearOrder V] → (Δ : Finset (Finset V)) → (V → V) → Equiv.Perm (VIII1STEP.VS Δ) :=
fun {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (f : V → V) ↦
  if h : Set.BijOn f ↑(F16.verts Δ) ↑(F16.verts Δ) then Set.BijOn.equiv f h else 1
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs).

<a id="def-viii1step-rwp"></a>
**`VIII1STEP.rwP`** (line 153). `R^j ∘ w` on the vertices of `CPF(W)`, for an integer `j`.

```lean
def VIII1STEP.rwP : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → ℤ × W → Equiv.Perm (VIII1STEP.VS (F16.cpf cs χ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (p : ℤ × W) ↦
  VIII1STEP.permOf (F16.cpf cs χ) (F16.Rx χ) ^ p.1 * VIII1STEP.permOf (F16.cpf cs χ) (F16.act cs p.2)
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`VIII1STEP.permOf`](VERIFY-DEFINITIONS-3.md#def-viii1step-permof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-viii1step-isres"></a>
**`VIII1STEP.IsRes`** (line 157). `θ` is the restriction of `R^j ∘ w` to `CPF(W)_Y`.

```lean
def VIII1STEP.IsRes : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (Y : Submodule ℝ (B →₀ ℝ)) → ℤ × W → Equiv.Perm (VIII1STEP.VS (ROTCM.cpfOn cs χ Y)) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (p : ℤ × W)
    (θ : Equiv.Perm (VIII1STEP.VS (ROTCM.cpfOn cs χ Y))) ↦
  ∀ (v : VIII1STEP.VS (ROTCM.cpfOn cs χ Y)) (u : VIII1STEP.VS (F16.cpf cs χ)),
    ↑u = ↑v → ↑(θ v) = ↑((VIII1STEP.rwP χ p) u)
```

Uses: [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`VIII1STEP.rwP`](VERIFY-DEFINITIONS-3.md#def-viii1step-rwp), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon).

<a id="def-viii1step-thetah"></a>
**`VIII1STEP.ThetaH`** (line 161). `Θ_H`: the group generated by the restrictions of the `R^j ∘ w`, `(j, w) ∈ H`.

```lean
def VIII1STEP.ThetaH : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (Y : Submodule ℝ (B →₀ ℝ)) → Set (ℤ × W) → Subgroup (Equiv.Perm (VIII1STEP.VS (ROTCM.cpfOn cs χ Y))) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Subgroup.closure {θ : Equiv.Perm (VIII1STEP.VS (ROTCM.cpfOn cs χ Y)) | ∃ p ∈ H, VIII1STEP.IsRes χ Y p θ}
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`VIII1STEP.IsRes`](VERIFY-DEFINITIONS-3.md#def-viii1step-isres).

<a id="def-viii1step-eige"></a>
**`VIII1STEP.eigE`** (line 165). `{z ∈ Y ⊗ ℂ : w z = exp(-2πij/(h+2)) z for all (j, w) ∈ H}`.

```lean
def VIII1STEP.eigE : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → Submodule ℝ (B →₀ ℝ) → Set (ℤ × W) → Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) ↦
  Submodule.baseChange ℂ Y ⊓
    ⨅ p ∈ H,
      Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2))
        (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑p.1) / (↑χ.order + 2)))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-l71"></a>
**`VIII1STEP.L71`** (line 169). Theorem 7.1.

```lean
def VIII1STEP.L71 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)),
    (∀ t ∈ D, cs.IsReflection t) →
      Y = ROTCM.fixSet cs D →
        ∀ (H : Set (ℤ × W)),
          (∀ p ∈ H, Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) p.2) Y = Y) →
            (∀ p ∈ H, ∃! θ : Equiv.Perm (VIII1STEP.VS (ROTCM.cpfOn cs χ Y)), VIII1STEP.IsRes χ Y p θ) ∧
              (∀ θ ∈ VIII1STEP.ThetaH χ Y H, VIII1STEP.IsAutP (ROTCM.cpfOn cs χ Y) θ) ∧
                F1.IsPure (VIII1STEP.OrbG (ROTCM.cpfOn cs χ Y) (VIII1STEP.ThetaH χ Y H)) ∧
                  F1.dim (VIII1STEP.OrbG (ROTCM.cpfOn cs χ Y) (VIII1STEP.ThetaH χ Y H)) =
                      ↑(Module.finrank ℂ ↥(VIII1STEP.eigE χ Y H)) - 1 ∧
                    F1.IsCM (VIII1STEP.OrbG (ROTCM.cpfOn cs χ Y) (VIII1STEP.ThetaH χ Y H))
```

Uses: [`VIII1STEP.eigE`](VERIFY-DEFINITIONS-3.md#def-viii1step-eige), [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`ROTCM.fixSet`](VERIFY-DEFINITIONS.md#def-rotcm-fixset), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`VIII1STEP.ThetaH`](VERIFY-DEFINITIONS-3.md#def-viii1step-thetah), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp), [`ROTCM.cpfOn`](VERIFY-DEFINITIONS.md#def-rotcm-cpfon), [`VIII1STEP.IsRes`](VERIFY-DEFINITIONS-3.md#def-viii1step-isres).

<a id="def-viii1step-ld"></a>
**`VIII1STEP.LD`** (line 178). Theorem D: the multiplicity is the multiplicity as a root of the characteristic polynomial, and it is also the dimension of the eigenspace.

```lean
def VIII1STEP.LD : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  ∀ (w : W) (j : ℤ),
    VIII1STEP.IsAutP (F16.cpf cs χ) (VIII1STEP.rwP χ (j, w)) ∧
      ∀ (s : ℕ),
        s =
            Polynomial.rootMultiplicity (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑j) / (↑χ.order + 2)))
              (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) w)).charpoly →
          s =
              Module.finrank ℂ
                ↥(Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) w))
                    (Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑j) / (↑χ.order + 2)))) ∧
            F1.IsPure (VIII1STEP.OrbG (F16.cpf cs χ) (Subgroup.zpowers (VIII1STEP.rwP χ (j, w)))) ∧
              F1.dim (VIII1STEP.OrbG (F16.cpf cs χ) (Subgroup.zpowers (VIII1STEP.rwP χ (j, w)))) = ↑s - 1 ∧
                F1.IsCM (VIII1STEP.OrbG (F16.cpf cs χ) (Subgroup.zpowers (VIII1STEP.rwP χ (j, w))))
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`VIII1STEP.rwP`](VERIFY-DEFINITIONS-3.md#def-viii1step-rwp), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-comp"></a>
**`VIII1STEP.Comp`** (line 192). The irreducible components: the connected components of the Coxeter graph.

```lean
@[reducible] def VIII1STEP.Comp : {B : Type} → CoxeterMatrix B → Type :=
fun {B : Type} (M : CoxeterMatrix B) ↦ (F16.coxeterGraph M).ConnectedComponent
```

Uses: [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-viii1step-inc"></a>
**`VIII1STEP.InC`** (line 195). the node `b` belongs to the component `k`.

```lean
def VIII1STEP.InC : {B : Type} → (M : CoxeterMatrix B) → VIII1STEP.Comp M → B → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (k : VIII1STEP.Comp M) (b : B) ↦ (F16.coxeterGraph M).connectedComponentMk b = k
```

Uses: [`VIII1STEP.Comp`](VERIFY-DEFINITIONS-3.md#def-viii1step-comp), [`F16.coxeterGraph`](VERIFY-DEFINITIONS.md#def-f16-coxetergraph).

<a id="def-viii1step-decc"></a>
**`VIII1STEP.decC`** (line 198). 

```lean
@[instance_reducible] def VIII1STEP.decC : {B : Type} →
  (M : CoxeterMatrix B) → (k : VIII1STEP.Comp M) → DecidablePred (VIII1STEP.InC M k) :=
fun {B : Type} (M : CoxeterMatrix B) (k : VIII1STEP.Comp M) ↦ Classical.decPred (VIII1STEP.InC M k)
```

Uses: [`VIII1STEP.InC`](VERIFY-DEFINITIONS-3.md#def-viii1step-inc), [`VIII1STEP.Comp`](VERIFY-DEFINITIONS-3.md#def-viii1step-comp).

<a id="def-viii1step-deccomp"></a>
**`VIII1STEP.decComp`** (line 202). 

```lean
@[instance_reducible] def VIII1STEP.decComp : {B : Type} → (M : CoxeterMatrix B) → DecidableEq (VIII1STEP.Comp M) :=
fun {B : Type} (M : CoxeterMatrix B) ↦ Classical.decEq (VIII1STEP.Comp M)
```

Uses: [`VIII1STEP.Comp`](VERIFY-DEFINITIONS-3.md#def-viii1step-comp).

<a id="def-viii1step-facc"></a>
**`VIII1STEP.facC`** (line 223). The irreducible factor `W_k` with its colouring: the Coxeter system on the nodes of the component `k`, with the restricted matrix and the restricted colouring.

```lean
def VIII1STEP.facC : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → VIII1STEP.Comp M → F18.CoxFactor :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : VIII1STEP.Comp M) ↦
  { B := { b : B // VIII1STEP.InC M k b }, instFintype := inferInstance, instDecEq := inferInstance,
    M := HXBRGAux.restr M (VIII1STEP.InC M k), G := (HXBRGAux.restr M (VIII1STEP.InC M k)).Group,
    instGroup := inferInstance, instFinite := ⋯, cs := (HXBRGAux.restr M (VIII1STEP.InC M k)).toCoxeterSystem,
    chi := HXBRGAux.chiR cs ⋯ χ, irr := ⋯ }
```

Uses: [`HXBRGAux.restr`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-restr), [`VIII1STEP.InC`](VERIFY-DEFINITIONS-3.md#def-viii1step-inc), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`VIII1STEP.Comp`](VERIFY-DEFINITIONS-3.md#def-viii1step-comp), [`HXBRGAux.chiR`](VERIFY-DEFINITIONS-2.md#def-hxbrgaux-chir), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.decC`](VERIFY-DEFINITIONS-3.md#def-viii1step-decc).

<a id="def-viii1step-embc"></a>
**`VIII1STEP.embC`** (line 230). The inclusion of the vertices of `CPF(W_k)` in the vertices of `CPF(W)`: the coordinates at the nodes of the other components are zero.

```lean
def VIII1STEP.embC : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (k : VIII1STEP.Comp M) → F16.CPFVtx (VIII1STEP.facC cs χ k).B → F16.CPFVtx B :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : VIII1STEP.Comp M) (v : F16.CPFVtx (VIII1STEP.facC cs χ k).B) ↦
  { root := Finsupp.mapDomain Subtype.val v.root, pt := Finsupp.mapDomain Subtype.val v.pt }
```

Uses: [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`VIII1STEP.InC`](VERIFY-DEFINITIONS-3.md#def-viii1step-inc), [`VIII1STEP.Comp`](VERIFY-DEFINITIONS-3.md#def-viii1step-comp), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.facC`](VERIFY-DEFINITIONS-3.md#def-viii1step-facc).

<a id="def-viii1step-dihg"></a>
**`VIII1STEP.dihG`** (line 234). the group `⟨R, S_1⟩` of automorphisms of `CPF(Q)`.

```lean
def VIII1STEP.dihG : (Q : F18.CoxFactor) → Subgroup (Equiv.Perm (VIII1STEP.VS (F16.cpf Q.cs Q.chi))) :=
fun (Q : F18.CoxFactor) ↦
  Subgroup.closure
    {VIII1STEP.permOf (F16.cpf Q.cs Q.chi) (F16.Rx Q.chi), VIII1STEP.permOf (F16.cpf Q.cs Q.chi) (F16.Sx Q.chi)}
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Sx`](VERIFY-DEFINITIONS.md#def-f16-sx), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.Rx`](VERIFY-DEFINITIONS.md#def-f16-rx), [`VIII1STEP.permOf`](VERIFY-DEFINITIONS-3.md#def-viii1step-permof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf).

<a id="def-viii1step-l73"></a>
**`VIII1STEP.L73`** (line 238). Theorem 7.3, with the components from the group.

```lean
def VIII1STEP.L73 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) ↦
  (∃ (e : W ≃* ((k : VIII1STEP.Comp M) → (VIII1STEP.facC cs χ k).G)),
      ∀ (k : VIII1STEP.Comp M) (b : { b : B // VIII1STEP.InC M k b }),
        e (cs.simple ↑b) = Pi.mulSingle k ((VIII1STEP.facC cs χ k).cs.simple b)) ∧
    ((∀ (v : F16.CPFVtx B),
          v ∈ F16.verts (F16.cpf cs χ) ↔
            ∃ (k : VIII1STEP.Comp M),
              ∃ x ∈ F16.verts (F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi),
                VIII1STEP.embC cs χ k x = v) ∧
        (∀ (k : VIII1STEP.Comp M),
            ∀ x ∈ F16.verts (F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi),
              ∀ (k' : VIII1STEP.Comp M),
                ∀ x' ∈ F16.verts (F16.cpf (VIII1STEP.facC cs χ k').cs (VIII1STEP.facC cs χ k').chi),
                  VIII1STEP.embC cs χ k x = VIII1STEP.embC cs χ k' x' → ⟨k, x⟩ = ⟨k', x'⟩) ∧
          ∀ (s : Finset (F16.CPFVtx B)) (t : (k : VIII1STEP.Comp M) → Finset (F16.CPFVtx (VIII1STEP.facC cs χ k).B)),
            (∀ (k : VIII1STEP.Comp M),
                t k ⊆ F16.verts (F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi)) →
              (∀ (v : F16.CPFVtx B), v ∈ s ↔ ∃ (k : VIII1STEP.Comp M), ∃ x ∈ t k, VIII1STEP.embC cs χ k x = v) →
                (s ∈ F16.cpf cs χ ↔
                  ∀ (k : VIII1STEP.Comp M), t k ∈ F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi)) ∧
      ∀ (T : Equiv.Perm (VIII1STEP.VS (F16.cpf cs χ))) (π : Equiv.Perm (VIII1STEP.Comp M)),
        VIII1STEP.IsAutP (F16.cpf cs χ) T →
          (∀ (k : VIII1STEP.Comp M),
              {v : F16.CPFVtx B |
                  ∃ (u : VIII1STEP.VS (F16.cpf cs χ)),
                    (∃ x ∈ F16.verts (F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi),
                        ↑u = VIII1STEP.embC cs χ k x) ∧
                      ↑(T u) = v} =
                {v : F16.CPFVtx B |
                  ∃ x ∈ F16.verts (F16.cpf (VIII1STEP.facC cs χ (π k)).cs (VIII1STEP.facC cs χ (π k)).chi),
                    v = VIII1STEP.embC cs χ (π k) x}) →
            (∀ (k₀ : VIII1STEP.Comp M),
                ∃ (k : VIII1STEP.Comp M),
                  π.SameCycle k₀ k ∧
                    ∃ F ∈ VIII1STEP.dihG (VIII1STEP.facC cs χ k),
                      ∃ (g : (VIII1STEP.facC cs χ k).G),
                        ∀ (x : VIII1STEP.VS (F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi))
                          (u : VIII1STEP.VS (F16.cpf cs χ)),
                          ↑u = VIII1STEP.embC cs χ k ↑x →
                            ↑((T ^ Function.minimalPeriod (⇑π) k) u) =
                              VIII1STEP.embC cs χ k
                                ↑(F
                                    ((VIII1STEP.permOf (F16.cpf (VIII1STEP.facC cs χ k).cs (VIII1STEP.facC cs χ k).chi)
                                        (F16.act (VIII1STEP.facC cs χ k).cs g))
                                      x))) →
              F1.IsPure (VIII1STEP.OrbG (F16.cpf cs χ) (Subgroup.zpowers T)) ∧
                F1.IsCM (VIII1STEP.OrbG (F16.cpf cs χ) (Subgroup.zpowers T))
```

Uses: [`VIII1STEP.decComp`](VERIFY-DEFINITIONS-3.md#def-viii1step-deccomp), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`VIII1STEP.InC`](VERIFY-DEFINITIONS-3.md#def-viii1step-inc), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`VIII1STEP.OrbG`](VERIFY-DEFINITIONS-3.md#def-viii1step-orbg), [`F1.IsCM`](VERIFY-DEFINITIONS.md#def-f1-iscm), [`VIII1STEP.embC`](VERIFY-DEFINITIONS-3.md#def-viii1step-embc), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F16.AtomOf`](VERIFY-DEFINITIONS.md#def-f16-atomof), [`VIII1STEP.permOf`](VERIFY-DEFINITIONS-3.md#def-viii1step-permof), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`VIII1STEP.dihG`](VERIFY-DEFINITIONS-3.md#def-viii1step-dihg), [`F16.act`](VERIFY-DEFINITIONS.md#def-f16-act), [`F1.IsPure`](VERIFY-DEFINITIONS.md#def-f1-ispure), [`VIII1STEP.VS`](VERIFY-DEFINITIONS-3.md#def-viii1step-vs), [`VIII1STEP.Comp`](VERIFY-DEFINITIONS-3.md#def-viii1step-comp), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.AtomOf.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-atomof-linearorder), [`VIII1STEP.facC`](VERIFY-DEFINITIONS-3.md#def-viii1step-facc), [`VIII1STEP.IsAutP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isautp).

<a id="def-viii1step-isfacep"></a>
**`VIII1STEP.IsFaceP`** (line 261). A face of the convex set `P`: the set of the points of `P` where a linear form takes a value that is its maximum on `P`; the empty set is allowed.

```lean
def VIII1STEP.IsFaceP : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set U → Set U → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (P F : Set U) ↦
  ∃ (L : U →ₗ[ℝ] ℝ) (c : ℝ), (∀ p ∈ P, L p ≤ c) ∧ F = {p : U | p ∈ P ∧ L p = c}
```

<a id="def-viii1step-coneover"></a>
**`VIII1STEP.coneOver`** (line 264). The cone over a set `F`: `0` and all `t p`, `t ≥ 0`, `p ∈ F`.

```lean
def VIII1STEP.coneOver : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set U → Set U :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (F : Set U) ↦
  {z : U | z = 0 ∨ ∃ (t : ℝ), 0 ≤ t ∧ ∃ p ∈ F, z = t • p}
```

<a id="def-viii1step-isfacec"></a>
**`VIII1STEP.IsFaceC`** (line 267). A face of the cone `K`: the zero set in `K` of a linear form that is not negative on `K`.

```lean
def VIII1STEP.IsFaceC : {U : Type} → [inst : AddCommGroup U] → [_root_.Module ℝ U] → Set U → Set U → Prop :=
fun {U : Type} [AddCommGroup U] [_root_.Module ℝ U] (K F : Set U) ↦
  ∃ (L : U →ₗ[ℝ] ℝ), (∀ z ∈ K, 0 ≤ L z) ∧ F = {z : U | z ∈ K ∧ L z = 0}
```

<a id="def-viii1step-raysp"></a>
**`VIII1STEP.raysP`** (line 276). The vectors `ρ_1(v)`, `ρ_2(v)` of all vertices `v` of `CPF(W)`; the first Boolean gives the copy.

```lean
def VIII1STEP.raysP : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) | ∃ (b : Bool), ∃ v ∈ F16.verts (F16.cpf cs χ), z = F74.xiRay χ k { half := b, vtx := v }}
```

Uses: [`F74.xiRay`](VERIFY-DEFINITIONS.md#def-f74-xiray), [`F16.verts`](VERIFY-DEFINITIONS.md#def-f16-verts), [`F16.CPFVtx`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx), [`F74.XiVtx`](VERIFY-DEFINITIONS.md#def-f74-xivtx), [`F16.CPFVtx.linearOrder`](VERIFY-DEFINITIONS.md#def-f16-cpfvtx-linearorder), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.cpf`](VERIFY-DEFINITIONS.md#def-f16-cpf), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-l92"></a>
**`VIII1STEP.L92`** (line 280). Proposition 9.2 for a colouring, the weights and a decoration (the times modulo `2(h+2)`).

```lean
def VIII1STEP.L92 : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  (∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
      FANPOLY.LinearOnCones cs χ ω k f ∧
        FANPOLY.StrictlyConvex cs χ ω k f ∧
          (∀ z ∈ VIII1STEP.raysP cs χ k, f z = 1) ∧
            (convexHull ℝ) (VIII1STEP.raysP cs χ k) = {z : (B →₀ ℝ) × (B →₀ ℝ) | f z ≤ 1}) ∧
    FANZETA.cones cs χ ω k =
        {K : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
          ∃ (F : Set ((B →₀ ℝ) × (B →₀ ℝ))),
            VIII1STEP.IsFaceP ((convexHull ℝ) (VIII1STEP.raysP cs χ k)) F ∧
              F ≠ (convexHull ℝ) (VIII1STEP.raysP cs χ k) ∧ K = VIII1STEP.coneOver F} ∧
      Set.extremePoints ℝ ((convexHull ℝ) (VIII1STEP.raysP cs χ k)) = VIII1STEP.raysP cs χ k ∧
        ∃ (r : ℝ),
          0 < r ∧
            ∀ z ∈ VIII1STEP.raysP cs χ k,
              ((F16.CoxeterMatrix.geometricForm M) z.1) z.1 + ((F16.CoxeterMatrix.geometricForm M) z.2) z.2 = r
```

Uses: [`VIII1STEP.coneOver`](VERIFY-DEFINITIONS-3.md#def-viii1step-coneover), [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`VIII1STEP.raysP`](VERIFY-DEFINITIONS-3.md#def-viii1step-raysp), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`VIII1STEP.IsFaceP`](VERIFY-DEFINITIONS-3.md#def-viii1step-isfacep), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-fanall"></a>
**`VIII1STEP.FanAll`** (line 287). The doubled fan of a system of places (`c`, `w`, `P`): the maximal cones and all their faces.

```lean
def VIII1STEP.FanAll : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        CoxeterSystem M W → W → (ℤ × B → B →₀ ℝ) → (ℤ × B → Prop) → ℕ → ℤ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (c : W) (w : ℤ × B → B →₀ ℝ)
    (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) ↦
  {F : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ K ∈ FTACY.FanW cs c w P n s, VIII1STEP.IsFaceC K F}
```

Uses: [`VIII1STEP.IsFaceC`](VERIFY-DEFINITIONS-3.md#def-viii1step-isfacec), [`FTACY.FanW`](VERIFY-DEFINITIONS-2.md#def-ftacy-fanw).

<a id="def-viii1step-mv"></a>
**`VIII1STEP.mv`** (line 291). The map `(t, i) ↦ (t + δ, i)`.

```lean
def VIII1STEP.mv : {B : Type} → ℤ → ℤ × B → ℤ × B :=
fun {B : Type} (δ : ℤ) (x : ℤ × B) ↦ (x.1 + δ, x.2)
```

<a id="def-viii1step-l96"></a>
**`VIII1STEP.L96`** (line 294). Theorem 9.6.

```lean
def VIII1STEP.L96 : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (B → B →₀ ℝ) → ((B →₀ ℝ) → ZMod (2 * (χ.order + 2))) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) ↦
  ∀ (l : List B),
    (∀ (i : B), i ∈ l) →
      l.Nodup →
        (∃ (ξ : B → ℤ), FTACY.HeightOf M l ξ) ∧
          ∀ (ξ : B → ℤ),
            FTACY.HeightOf M l ξ →
              ∀ (c : W) (w : ℤ × B → B →₀ ℝ),
                c = (List.map cs.simple l).prod →
                  w = FTACY.wO cs c ξ ω →
                    ∃ (g : W) (δ : ℤ),
                      (δ = 0 ∨ δ = 1) ∧
                        c = g * FANPLACE.gam χ * g⁻¹ ∧
                          Set.BijOn (VIII1STEP.mv δ) {x : ℤ × B | FTACY.PO ξ x} {x : ℤ × B | FANPLACE.Pl χ x} ∧
                            (∀ (x : ℤ × B),
                                FTACY.PO ξ x →
                                  w x =
                                      ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                        (FANPLACE.ll χ ω (VIII1STEP.mv δ x)) ∧
                                    FTACY.rt cs c w x =
                                      ((F16.CoxeterSystem.geometricRepresentation cs) g)
                                        (FANPLACE.dd χ (VIII1STEP.mv δ x))) ∧
                              (∀ (x : ℤ × B),
                                  FTACY.PO ξ x →
                                    FTACY.PO ξ (FTCOX.sig cs χ.order x) ∧
                                      VIII1STEP.mv δ (FTCOX.sig cs χ.order x) =
                                        FTCOX.sig cs χ.order (VIII1STEP.mv δ x)) ∧
                                (∀ (x y : ℤ × B),
                                    FTACY.PO ξ x →
                                      FTACY.PO ξ y →
                                        (FTCOX.Cmp cs c w χ.order x y ↔
                                          FTCOX.Cmp cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) χ.order (VIII1STEP.mv δ x)
                                            (VIII1STEP.mv δ y))) ∧
                                  (∀ (a : B → ℤ × B),
                                      (∀ (i : B), FTACY.PO ξ (a i)) →
                                        (FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ↔
                                            FTCOX.IsLst cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) (FANPLACE.Pl χ) χ.order
                                              fun (i : B) ↦ VIII1STEP.mv δ (a i)) ∧
                                          ∀ (a' : B → B →₀ ℝ),
                                            (∀ (i : B),
                                                a' i ∈ F16.aPos cs ∧ VIII1STEP.IsLift χ (a' i) (VIII1STEP.mv δ (a i))) →
                                              (FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ↔ FANCHAR.Lists χ a')) ∧
                                    (∀ (a b : B → ℤ × B),
                                        FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a →
                                          FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order b →
                                            (∀ (i j : B) (m : ℤ),
                                                (b j).1 - ↑χ.order ≤ (FTCOX.sg cs χ.order m (a i)).1 ∧
                                                    (FTCOX.sg cs χ.order m (a i)).1 ≤ (b j).1 + 1 ↔
                                                  m = FTCOX.kp χ.order a b i j) ∧
                                              (∀ (i j : B),
                                                  FTCOX.Ew cs χ.order a b i j =
                                                    FTCOX.Ew cs χ.order (fun (i : B) ↦ VIII1STEP.mv δ (a i))
                                                      (fun (j : B) ↦ VIII1STEP.mv δ (b j)) i j) ∧
                                                (∃! G : Matrix B B ℝ, FTCOX.IsWin cs c w χ.order a b G) ∧
                                                  ∀ (G : Matrix B B ℝ),
                                                    FTCOX.IsWin cs c w χ.order a b G →
                                                      FTCOX.IsWin cs (FANPLACE.gam χ) (FANPLACE.ll χ ω) χ.order
                                                          (fun (i : B) ↦ VIII1STEP.mv δ (a i))
                                                          (fun (j : B) ↦ VIII1STEP.mv δ (b j)) G ∧
                                                        G.det ≠ 0 ∧
                                                          ∀ (θ : ℝ),
                                                            0 < θ →
                                                              θ < Real.pi / (↑χ.order + 1) →
                                                                (Matrix.of fun (i j : B) ↦
                                                                        Real.sin (θ * ↑(FTCOX.Ew cs χ.order a b i j)) *
                                                                          G i j).det ≠
                                                                    0 ∧
                                                                  SignType.sign
                                                                      (Matrix.of fun (i j : B) ↦
                                                                          Real.sin
                                                                              (θ * ↑(FTCOX.Ew cs χ.order a b i j)) *
                                                                            G i j).det =
                                                                    SignType.sign G.det) ∧
                                      (∃ (a : B → ℤ × B) (b : B → ℤ × B) (G : Matrix B B ℝ),
                                          FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order a ∧
                                            FTCOX.IsLst cs c w (FTACY.PO ξ) χ.order b ∧
                                              FTCOX.IsWin cs c w χ.order a b G ∧
                                                (Matrix.of fun (i j : B) ↦
                                                      Real.sin
                                                          (Real.pi / (↑χ.order + 1) * ↑(FTCOX.Ew cs χ.order a b i j)) *
                                                        G i j).det =
                                                  0) ∧
                                        ∀ (s : ℤ),
                                          VIII1STEP.FanAll cs c w (FTACY.PO ξ) χ.order s = FANZETA.cones cs χ ω k
```

Uses: [`VIII1STEP.FanAll`](VERIFY-DEFINITIONS-3.md#def-viii1step-fanall), [`FTCOX.Cmp`](VERIFY-DEFINITIONS-2.md#def-ftcox-cmp), [`FTACY.HeightOf`](VERIFY-DEFINITIONS-2.md#def-ftacy-heightof), [`FTCOX.IsWin`](VERIFY-DEFINITIONS-2.md#def-ftcox-iswin), [`FANZETA.cones`](VERIFY-DEFINITIONS.md#def-fanzeta-cones), [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII1STEP.mv`](VERIFY-DEFINITIONS-3.md#def-viii1step-mv), [`FTCOX.kp`](VERIFY-DEFINITIONS-2.md#def-ftcox-kp), [`FTACY.rt`](VERIFY-DEFINITIONS-2.md#def-ftacy-rt), [`FTCOX.Ew`](VERIFY-DEFINITIONS-2.md#def-ftcox-ew), [`FTACY.wO`](VERIFY-DEFINITIONS-2.md#def-ftacy-wo), [`FTCOX.IsLst`](VERIFY-DEFINITIONS-2.md#def-ftcox-islst), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FTCOX.sig`](VERIFY-DEFINITIONS-2.md#def-ftcox-sig), [`FANPLACE.Pl`](VERIFY-DEFINITIONS.md#def-fanplace-pl), [`FTACY.PO`](VERIFY-DEFINITIONS-2.md#def-ftacy-po), [`FTCOX.sg`](VERIFY-DEFINITIONS-2.md#def-ftcox-sg), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-ist"></a>
**`VIII1STEP.IsT`** (line 326). `φ ∈ 𝒯`: a function `φ ≥ 0` on the labels whose support consists of pairwise compatible labels.

```lean
def VIII1STEP.IsT : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ((B →₀ ℝ) →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (φ : (B →₀ ℝ) →₀ ℝ) ↦
  (∀ (b : B →₀ ℝ), 0 ≤ φ b) ∧ φ.support ⊆ F16.aPos cs ∧ ∀ b ∈ φ.support, ∀ b' ∈ φ.support, b ≠ b' → F16.Compat χ b b'
```

Uses: [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Compat`](VERIFY-DEFINITIONS.md#def-f16-compat).

<a id="def-viii1step-istc"></a>
**`VIII1STEP.IsTC`** (line 330). `φ ∈ 𝒯_C` for the cluster `C` that `a` lists.

```lean
def VIII1STEP.IsTC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ((B →₀ ℝ) →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (a : B → B →₀ ℝ) (φ : (B →₀ ℝ) →₀ ℝ) ↦
  VIII1STEP.IsT χ φ ∧ ∀ b ∈ φ.support, ∃ (i : B), a i = b
```

Uses: [`VIII1STEP.IsT`](VERIFY-DEFINITIONS-3.md#def-viii1step-ist), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-viii1step-is0"></a>
**`VIII1STEP.Is0`** (line 333). `x` is the lift of the label `b` with a time in `[0, h+1]`.

```lean
def VIII1STEP.Is0 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) (x : ℤ × B) ↦
  VIII1STEP.IsLift χ b x ∧ 0 ≤ x.1 ∧ x.1 ≤ ↑χ.order + 1
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-isg"></a>
**`VIII1STEP.IsG`** (line 336). The numbers `G_ab` of the lift `y` of `b`: `e i` is the lift of the label `a i` in the window `[T - h, T + 1]`, `T` the time of `y`, and `d_y = ∑ g_i d_(e i)`.

```lean
def VIII1STEP.IsG : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → (B → ℤ × B) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (a : B → B →₀ ℝ) (y : ℤ × B) (e : B → ℤ × B) (g : B → ℝ) ↦
  (∀ (i : B), VIII1STEP.IsLift χ (a i) (e i) ∧ y.1 - ↑χ.order ≤ (e i).1 ∧ (e i).1 ≤ y.1 + 1) ∧
    FANPLACE.dd χ y = ∑ i : B, g i • FANPLACE.dd χ (e i)
```

Uses: [`FANPLACE.dd`](VERIFY-DEFINITIONS.md#def-fanplace-dd), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.IsLift`](VERIFY-DEFINITIONS-3.md#def-viii1step-islift), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-y0"></a>
**`VIII1STEP.y0`** (line 340). `y^0_C(b)`: the sum of `G_ab l_a` over the lifts with `t_a ≥ 0` and of `G_ab γ l_a` over those with `t_a < 0`.

```lean
def VIII1STEP.y0 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → ℤ × B) → (B → ℝ) → B →₀ ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (e : B → ℤ × B) (g : B → ℝ) ↦
  ∑ i : B with 0 ≤ (e i).1, g i • FANPLACE.ll χ ω (e i) +
    ∑ i : B with (e i).1 < 0,
      g i • ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.gam χ)) (FANPLACE.ll χ ω (e i))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANPLACE.gam`](VERIFY-DEFINITIONS-2.md#def-fanplace-gam), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii1step-zt"></a>
**`VIII1STEP.zt`** (line 345). `ζ^t v` in `V ⊕ iV`, `ζ = exp(iπ/(h+2))`.

```lean
def VIII1STEP.zt : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ)
    (v : B →₀ ℝ) ↦
  (Real.cos (↑t * (Real.pi / (↑χ.order + 2))) • v, Real.sin (↑t * (Real.pi / (↑χ.order + 2))) • v)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii1step-sgm"></a>
**`VIII1STEP.sgm`** (line 349). `σ_C(φ, ψ) = ∑_a ψ(a) ζ^(t_a) l_a + ∑_b φ(b) ζ^(t_b + 1) y^0_C(b)`, with the lifts `x i` of the labels `a i`, the lifts `y b` of the labels `b`, and the numbers `g b` with their lifts `e b`.

```lean
def VIII1STEP.sgm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B →₀ ℝ) →
              (B → B →₀ ℝ) →
                (B → ℤ × B) →
                  ((B →₀ ℝ) → ℤ × B) →
                    ((B →₀ ℝ) → B → ℤ × B) →
                      ((B →₀ ℝ) → B → ℝ) → ((B →₀ ℝ) →₀ ℝ) → ((B →₀ ℝ) →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω a : B → B →₀ ℝ) (x : B → ℤ × B) (y : (B →₀ ℝ) → ℤ × B) (e : (B →₀ ℝ) → B → ℤ × B) (g : (B →₀ ℝ) → B → ℝ)
    (φ ψ : (B →₀ ℝ) →₀ ℝ) ↦
  ∑ i : B, ψ (a i) • VIII1STEP.zt χ (x i).1 (FANPLACE.ll χ ω (x i)) +
    ∑ b ∈ φ.support, φ b • VIII1STEP.zt χ ((y b).1 + 1) (VIII1STEP.y0 χ ω (e b) (g b))
```

Uses: [`VIII1STEP.y0`](VERIFY-DEFINITIONS-3.md#def-viii1step-y0), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.zt`](VERIFY-DEFINITIONS-3.md#def-viii1step-zt), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii1step-act2"></a>
**`VIII1STEP.act2`** (line 354). The action of `t` on `V ⊕ iV`.

```lean
def VIII1STEP.act2 : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (t : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (((F16.CoxeterSystem.geometricRepresentation cs) t) z.1, ((F16.CoxeterSystem.geometricRepresentation cs) t) z.2)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-viii1step-isreflin"></a>
**`VIII1STEP.IsReflIn`** (line 358). `t` is the orthogonal reflection in the subspace `H`.

```lean
def VIII1STEP.IsReflIn : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → W → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (H : Submodule ℝ (B →₀ ℝ)) (t : W) ↦
  (∀ v ∈ H, ((F16.CoxeterSystem.geometricRepresentation cs) t) v = v) ∧
    ∀ (v : B →₀ ℝ), (∀ u ∈ H, FANPLACE.ip M u v = 0) → ((F16.CoxeterSystem.geometricRepresentation cs) t) v = -v
```

Uses: [`FANPLACE.ip`](VERIFY-DEFINITIONS.md#def-fanplace-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-viii1step-l107"></a>
**`VIII1STEP.L107`** (line 362). Proposition 10.7.

```lean
def VIII1STEP.L107 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ) ↦
  (∀ b ∈ F16.aPos cs, ∃! x : ℤ × B, VIII1STEP.Is0 χ b x) ∧
    (∀ (a : B → B →₀ ℝ),
        FANCHAR.Lists χ a →
          ∀ b ∈ F16.aPos cs,
            ∀ (y : ℤ × B), VIII1STEP.Is0 χ b y → ∃ (e : B → ℤ × B) (g : B → ℝ), VIII1STEP.IsG χ a y e g) ∧
      ∀ (a a' : B → B →₀ ℝ) (m : B),
        FANCHAR.Lists χ a →
          FANCHAR.Lists χ a' →
            (∀ (i : B), i ≠ m → a' i = a i) →
              a' m ≠ a m →
                ∀ (x x' : B → ℤ × B),
                  (∀ (i : B), VIII1STEP.Is0 χ (a i) (x i)) →
                    (∀ (i : B), VIII1STEP.Is0 χ (a' i) (x' i)) →
                      (x m).1 ≠ (x' m).1 ∧
                        Module.finrank ℝ
                                ↥(Submodule.span ℝ (Set.range fun (i : { i : B // i ≠ m }) ↦ FANPLACE.ll χ ω (x ↑i))) +
                              1 =
                            Fintype.card B ∧
                          (∃! t : W,
                              VIII1STEP.IsReflIn cs
                                (Submodule.span ℝ (Set.range fun (i : { i : B // i ≠ m }) ↦ FANPLACE.ll χ ω (x ↑i)))
                                t) ∧
                            ∀ (t : W),
                              VIII1STEP.IsReflIn cs
                                  (Submodule.span ℝ (Set.range fun (i : { i : B // i ≠ m }) ↦ FANPLACE.ll χ ω (x ↑i)))
                                  t →
                                cs.IsReflection t ∧
                                  (∀ (φ ψ : (B →₀ ℝ) →₀ ℝ) (y : (B →₀ ℝ) → ℤ × B) (e e' : (B →₀ ℝ) → B → ℤ × B)
                                      (g g' : (B →₀ ℝ) → B → ℝ),
                                      VIII1STEP.IsT χ φ →
                                        VIII1STEP.IsTC χ a ψ →
                                          VIII1STEP.IsTC χ a' ψ →
                                            (∀ b ∈ φ.support,
                                                VIII1STEP.Is0 χ b (y b) ∧
                                                  VIII1STEP.IsG χ a (y b) (e b) (g b) ∧
                                                    VIII1STEP.IsG χ a' (y b) (e' b) (g' b)) →
                                              ∀ (ε : ℝ),
                                                (ε = if (x m).1 < (x' m).1 then 1 else -1) →
                                                  (0 < ε * ∑ b ∈ φ.support, g b m * φ b →
                                                      VIII1STEP.sgm χ ω a' x' y e' g' φ ψ =
                                                        VIII1STEP.act2 cs t (VIII1STEP.sgm χ ω a x y e g φ ψ)) ∧
                                                    (ε * ∑ b ∈ φ.support, g b m * φ b < 0 →
                                                      VIII1STEP.sgm χ ω a' x' y e' g' φ ψ =
                                                        VIII1STEP.sgm χ ω a x y e g φ ψ)) ∧
                                    ((∀ (i : B), a i = -F16.simpleRoot i) → t = cs.simple m)
```

Uses: [`VIII1STEP.IsT`](VERIFY-DEFINITIONS-3.md#def-viii1step-ist), [`VIII1STEP.sgm`](VERIFY-DEFINITIONS-3.md#def-viii1step-sgm), [`F16.aPos`](VERIFY-DEFINITIONS.md#def-f16-apos), [`VIII1STEP.IsTC`](VERIFY-DEFINITIONS-3.md#def-viii1step-istc), [`VIII1STEP.IsG`](VERIFY-DEFINITIONS-3.md#def-viii1step-isg), [`VIII1STEP.Is0`](VERIFY-DEFINITIONS-3.md#def-viii1step-is0), [`FANCHAR.Lists`](VERIFY-DEFINITIONS.md#def-fanchar-lists), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`VIII1STEP.act2`](VERIFY-DEFINITIONS-3.md#def-viii1step-act2), [`VIII1STEP.IsReflIn`](VERIFY-DEFINITIONS-3.md#def-viii1step-isreflin), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot), [`FANPLACE.ll`](VERIFY-DEFINITIONS.md#def-fanplace-ll).

<a id="def-viii1step-cx"></a>
**`VIII1STEP.cx`** (line 1150). `(x, y) ↦ x + i y`.

```lean
def VIII1STEP.cx : (U : Type) →
  [inst : AddCommGroup U] → [inst_1 : _root_.Module ℝ U] → U × U →ₗ[ℝ] TensorProduct ℝ ℂ U :=
fun (U : Type) [AddCommGroup U] [_root_.Module ℝ U] ↦
  ((TensorProduct.mk ℝ ℂ U) 1).coprod ((TensorProduct.mk ℝ ℂ U) Complex.I)
```

## File `Library/Steps/Viii93u.lean`

<a id="def-viii93u-dadj"></a>
**`VIII93U.dAdj`** (line 16). the edges of the diagram `D_n`: the nodes `0, …, n - 2` form a path, and the node `n - 1` is joined to the node `n - 3`.

```lean
def VIII93U.dAdj : ℕ → ℕ → ℕ → Prop :=
fun (n i j : ℕ) ↦ i + 1 = j ∧ j + 1 < n ∨ j + 1 = i ∧ i + 1 < n ∨ i + 3 = n ∧ j + 1 = n ∨ j + 3 = n ∧ i + 1 = n
```

<a id="def-viii93u-instdecidabledadj"></a>
**`VIII93U.instDecidableDAdj`** (line 19). 

```lean
@[instance_reducible] def VIII93U.instDecidableDAdj : (n i j : ℕ) → Decidable (VIII93U.dAdj n i j) :=
fun (n i j : ℕ) ↦ id inferInstance
```

Uses: [`VIII93U.dAdj`](VERIFY-DEFINITIONS-3.md#def-viii93u-dadj).

<a id="def-viii93u-dn"></a>
**`VIII93U.Dn`** (line 21). the Coxeter matrix of type `D_n` (`n ≥ 4`).

```lean
def VIII93U.Dn : (n : ℕ) → CoxeterMatrix (Fin n) :=
fun (n : ℕ) ↦
  { M := Matrix.of fun (i j : Fin n) ↦ if i = j then 1 else if VIII93U.dAdj n ↑i ↑j then 3 else 2, isSymm := ⋯,
    diagonal := ⋯, off_diagonal := ⋯ }
```

Uses: [`VIII93U.instDecidableDAdj`](VERIFY-DEFINITIONS-3.md#def-viii93u-instdecidabledadj), [`VIII93U.dAdj`](VERIFY-DEFINITIONS-3.md#def-viii93u-dadj).

<a id="def-viii93u-rigidfan"></a>
**`VIII93U.RigidFan`** (line 32). The statement for the Coxeter matrix `M`.

```lean
def VIII93U.RigidFan : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → Prop :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) ↦
  ∀ (W : Type) [inst_2 : Group W] [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ),
    F74.IsFundamentalWeights M ω →
      ∀ (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
        F74.IsDecoration cs χ k →
          (∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ),
              FANPOLY.LinearOnCones cs χ ω k f →
                ConvexOn ℝ Set.univ f → ∃ (L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ), ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), f z = L z) ∧
            (¬∃ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ), FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f) ∧
              (¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ))), FANPOLY.IsFaceFanOf cs χ ω k P) ∧
                ¬∃ (P : Set ((B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ)), FANPOLY.IsNormalFanOf cs χ ω k P
```

Uses: [`FANPOLY.LinearOnCones`](VERIFY-DEFINITIONS.md#def-fanpoly-linearoncones), [`F74.IsFundamentalWeights`](VERIFY-DEFINITIONS.md#def-f74-isfundamentalweights), [`FANPOLY.IsNormalFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isnormalfanof), [`FANPOLY.StrictlyConvex`](VERIFY-DEFINITIONS.md#def-fanpoly-strictlyconvex), [`FANPOLY.IsFaceFanOf`](VERIFY-DEFINITIONS.md#def-fanpoly-isfacefanof), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F74.IsDecoration`](VERIFY-DEFINITIONS.md#def-f74-isdecoration), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii93u-isbranched"></a>
**`VIII93U.IsBranched`** (line 40). The diagram of `M` is simply laced with one branch node `b`.

```lean
def VIII93U.IsBranched : {B : Type} → CoxeterMatrix B → Prop :=
fun {B : Type} (M : CoxeterMatrix B) ↦
  ∃ (b : B) (κ : Type) (x : Fintype κ) (r : κ → ℕ) (p : κ → ℕ → B),
    3 ≤ Fintype.card κ ∧
      (∀ (i : κ), 2 ≤ r i ∧ p i (r i) = b) ∧
        (∀ (x : B), ∃ (i : κ) (j : ℕ), 1 ≤ j ∧ j ≤ r i ∧ x = p i j) ∧
          (∀ (i : κ) (j : ℕ) (i' : κ) (j' : ℕ),
              1 ≤ j → j < r i → 1 ≤ j' → j' ≤ r i' → p i j = p i' j' → i = i' ∧ j = j') ∧
            ∀ (x y : B),
              (x = y → M.M x y = 1) ∧
                (x ≠ y →
                    (∃ (i : κ) (j : ℕ), 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1))) →
                      M.M x y = 3) ∧
                  (x ≠ y →
                    (¬∃ (i : κ) (j : ℕ),
                          1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1))) →
                      M.M x y = 2)
```

<a id="def-viii93u-ang"></a>
**`VIII93U.ang`** (line 338). the angle of the fan.

```lean
def VIII93U.ang : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  Real.pi / (↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY-DEFINITIONS.md#def-f16-bicolouring-order).

<a id="def-viii93u-zl"></a>
**`VIII93U.zL`** (line 345). the map `v ↦ ζ^n v` on real vectors.

```lean
def VIII93U.zL : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (n : ℤ) ↦
  { toFun := fun (v : B →₀ ℝ) ↦ FANREAL.zpw χ n (v, 0), map_add' := ⋯, map_smul' := ⋯ }
```

Uses: [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`FANREAL.zpw`](VERIFY-DEFINITIONS-2.md#def-fanreal-zpw).

## File `Library/StepsL3s/L3split.lean`

<a id="def-hxrf-grp"></a>
**`HXRF.grp`** (line 106). The geometric representation of `u ∈ Q`.

```lean
def HXRF.grp : (Q : F18.CoxFactor) → Q.G → (Q.B →₀ ℝ) →ₗ[ℝ] Q.B →₀ ℝ :=
fun (Q : F18.CoxFactor) (u : Q.G) ↦ (F16.CoxeterSystem.geometricRepresentation Q.cs) u
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-hxrf-inj"></a>
**`HXRF.InJ`** (line 143). `k ∈ J`: white for `F = S`, black for `F = SR` (`true` = black).

```lean
def HXRF.InJ : (Q : F18.CoxFactor) → F16.Refl → Q.B → Prop :=
fun (Q : F18.CoxFactor) (F : F16.Refl) (k : Q.B) ↦
  Q.chi.colour k =
    match F with
    | F16.Refl.S => false
    | F16.Refl.SR => true
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring), [`F16.Refl`](VERIFY-DEFINITIONS.md#def-f16-refl).

<a id="def-hxrf-bf"></a>
**`HXRF.bf`** (line 657). The kit form `( , )`.

```lean
def HXRF.bf : (Q : F18.CoxFactor) → (Q.B →₀ ℝ) → (Q.B →₀ ℝ) → ℝ :=
fun (Q : F18.CoxFactor) (x y : Q.B →₀ ℝ) ↦ ((F16.CoxeterMatrix.geometricForm Q.M) x) y
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.CoxeterMatrix.geometricForm`](VERIFY-DEFINITIONS.md#def-f16-coxetermatrix-geometricform).

<a id="def-hxrf-isposroot"></a>
**`HXRF.IsPosRoot`** (line 666). A positive root of the library.

```lean
def HXRF.IsPosRoot : (Q : F18.CoxFactor) → (Q.B →₀ ℝ) → Prop :=
fun (Q : F18.CoxFactor) (v : Q.B →₀ ℝ) ↦ v ∈ F16.roots Q.cs ∧ ∀ (i : Q.B), 0 ≤ v i
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots).

## File `Library/StepsL3s/Shend.lean`

<a id="def-shl-isshelling"></a>
**`SHL.IsShelling`** (line 33). `K` is the set of all subsets of the `Fc i`, `N > 0`; the `Fc i` are different and all have `dim K + 1` vertices; and for `i < j` there is `k < j` with `Fc i ∩ Fc j ⊆ Fc k` such that `Fc k ∩ Fc j` is `Fc j` without one vertex.

```lean
def SHL.IsShelling.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → ℕ → (ℕ → Finset V) → Prop :=
fun {V : Type u_1} [LinearOrder V] (K : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V) ↦
  0 < N ∧
    (∀ (S : Finset V), S ∈ K ↔ ∃ i < N, S ⊆ Fc i) ∧
      (∀ i < N, ↑(Fc i).card = F1.dim K + 1) ∧
        ∀ (i j : ℕ),
          i < j → j < N → Fc i ≠ Fc j ∧ ∃ k < j, Fc i ∩ Fc j ⊆ Fc k ∧ ∃ x ∈ Fc j, Fc k ∩ Fc j = (Fc j).erase x
```

Uses: [`F1.dim`](VERIFY-DEFINITIONS.md#def-f1-dim).

<a id="def-shl-shellable"></a>
**`SHL.Shellable`** (line 39). it has a shelling by facets with `dim K + 1` vertices.

```lean
def SHL.Shellable.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Prop :=
fun {V : Type u_1} [LinearOrder V] (K : Finset (Finset V)) ↦ ∃ (N : ℕ) (Fc : ℕ → Finset V), SHL.IsShelling K N Fc
```

Uses: [`SHL.IsShelling`](VERIFY-DEFINITIONS-3.md#def-shl-isshelling).

## File `Library/StepsL3s/Tdim.lean`

<a id="def-dimc-rp"></a>
**`DIMC.RP`** (line 30). The roots orthogonal to all vectors of `X`.

```lean
def DIMC.RP : (Q : F18.CoxFactor) → Set (Q.B →₀ ℝ) → Set (Q.B →₀ ℝ) :=
fun (Q : F18.CoxFactor) (X : Set (Q.B →₀ ℝ)) ↦ {g : Q.B →₀ ℝ | g ∈ F16.roots Q.cs ∧ ∀ x ∈ X, HXRF.bf Q g x = 0}
```

Uses: [`HXRF.bf`](VERIFY-DEFINITIONS-3.md#def-hxrf-bf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.roots`](VERIFY-DEFINITIONS.md#def-f16-roots).

<a id="def-dimc-ps"></a>
**`DIMC.PS`** (line 33). The part of the set of roots `R` in the positive system `y Φ⁺`.

```lean
def DIMC.PS : (Q : F18.CoxFactor) → Q.G → Set (Q.B →₀ ℝ) → Set (Q.B →₀ ℝ) :=
fun (Q : F18.CoxFactor) (y : Q.G) (R : Set (Q.B →₀ ℝ)) ↦ {g : Q.B →₀ ℝ | g ∈ R ∧ HXRF.IsPosRoot Q ((HXRF.grp Q y⁻¹) g)}
```

Uses: [`HXRF.IsPosRoot`](VERIFY-DEFINITIONS-3.md#def-hxrf-isposroot), [`HXRF.grp`](VERIFY-DEFINITIONS-3.md#def-hxrf-grp), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-dimc-smp"></a>
**`DIMC.Smp`** (line 36). those that are no nonnegative combination of the others.

```lean
def DIMC.Smp : (Q : F18.CoxFactor) → Set (Q.B →₀ ℝ) → Set (Q.B →₀ ℝ) :=
fun (Q : F18.CoxFactor) (P : Set (Q.B →₀ ℝ)) ↦ {a : Q.B →₀ ℝ | a ∈ P ∧ a ∉ Submodule.span NNReal (P \ {a})}
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-dimc-jn"></a>
**`DIMC.Jn`** (line 60). different and not orthogonal.

```lean
def DIMC.Jn : (Q : F18.CoxFactor) → (Q.B →₀ ℝ) → (Q.B →₀ ℝ) → Prop :=
fun (Q : F18.CoxFactor) (x y : Q.B →₀ ℝ) ↦ x ≠ y ∧ HXRF.bf Q x y ≠ 0
```

Uses: [`HXRF.bf`](VERIFY-DEFINITIONS-3.md#def-hxrf-bf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-dimc-iscomps"></a>
**`DIMC.IsCompS`** (line 63). `C` is a connected component of `Z` for the relation `Jn`.

```lean
def DIMC.IsCompS : (Q : F18.CoxFactor) → Set (Q.B →₀ ℝ) → Set (Q.B →₀ ℝ) → Prop :=
fun (Q : F18.CoxFactor) (Z C : Set (Q.B →₀ ℝ)) ↦
  C ⊆ Z ∧
    C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ Z, DIMC.Jn Q x y → y ∈ C) ∧
        ∀ D ⊆ C, D.Nonempty → (∀ x ∈ D, ∀ y ∈ C, DIMC.Jn Q x y → y ∈ D) → D = C
```

Uses: [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`DIMC.Jn`](VERIFY-DEFINITIONS-3.md#def-dimc-jn).

<a id="def-dimc-oddshape"></a>
**`DIMC.OddShape`** (line 68). `C` is a component of `Z`, `b` has exactly three neighbours in `C`, and all components of `C - b` have an odd number of elements.

```lean
def DIMC.OddShape : (Q : F18.CoxFactor) → Set (Q.B →₀ ℝ) → Set (Q.B →₀ ℝ) → (Q.B →₀ ℝ) → Prop :=
fun (Q : F18.CoxFactor) (Z C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ) ↦
  DIMC.IsCompS Q Z C ∧
    b ∈ C ∧
      {y : Q.B →₀ ℝ | y ∈ C ∧ DIMC.Jn Q b y}.ncard = 3 ∧
        ∀ (D : Set (Q.B →₀ ℝ)), DIMC.IsCompS Q (C \ {b}) D → Odd D.ncard
```

Uses: [`DIMC.IsCompS`](VERIFY-DEFINITIONS-3.md#def-dimc-iscomps), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`DIMC.Jn`](VERIFY-DEFINITIONS-3.md#def-dimc-jn).

<a id="def-dimc-oddat"></a>
**`DIMC.OddAt`** (line 72). `OddShape`, and `w` acts on the span of `C` as an element of the group of `C` (an element that fixes all vectors orthogonal to `C`).

```lean
def DIMC.OddAt : (Q : F18.CoxFactor) → Set (Q.B →₀ ℝ) → Set (Q.B →₀ ℝ) → Q.G → (Q.B →₀ ℝ) → Prop :=
fun (Q : F18.CoxFactor) (Z C : Set (Q.B →₀ ℝ)) (w : Q.G) (b : Q.B →₀ ℝ) ↦
  DIMC.OddShape Q Z C b ∧
    ∃ (v : Q.G),
      (∀ (x : Q.B →₀ ℝ), (∀ c ∈ C, HXRF.bf Q c x = 0) → (HXRF.grp Q v) x = x) ∧
        ∀ c ∈ C, (HXRF.grp Q w) c = (HXRF.grp Q v) c
```

Uses: [`DIMC.OddShape`](VERIFY-DEFINITIONS-3.md#def-dimc-oddshape), [`HXRF.grp`](VERIFY-DEFINITIONS-3.md#def-hxrf-grp), [`HXRF.bf`](VERIFY-DEFINITIONS-3.md#def-hxrf-bf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor).

<a id="def-dimc-br"></a>
**`DIMC.Br`** (line 76). it has exactly three neighbours.

```lean
def DIMC.Br : (Q : F18.CoxFactor) → Q.B → Prop :=
fun (Q : F18.CoxFactor) (b : Q.B) ↦ {j : Q.B | j ≠ b ∧ HXRF.bf Q (F16.simpleRoot b) (F16.simpleRoot j) ≠ 0}.ncard = 3
```

Uses: [`HXRF.bf`](VERIFY-DEFINITIONS-3.md#def-hxrf-bf), [`F18.CoxFactor`](VERIFY-DEFINITIONS.md#def-f18-coxfactor), [`F16.simpleRoot`](VERIFY-DEFINITIONS.md#def-f16-simpleroot).

## File `Library/StepsTwo/Cvlayer.lean`

<a id="def-p2t1-isflat"></a>
**`P2T1.IsFlat`** (line 71). an intersection of reflecting hyperplanes, i.e. of the fixed spaces of a finite set of reflections (the empty set gives `V`).

```lean
def P2T1.IsFlat : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  ∃ (A : Finset W), (∀ t ∈ A, cs.IsReflection t) ∧ X = ⨅ t ∈ A, PRINTBR.fixSp cs t
```

Uses: [`PRINTBR.fixSp`](VERIFY-DEFINITIONS-3.md#def-printbr-fixsp).

<a id="def-p2t1-ismobius"></a>
**`P2T1.IsMobius`** (line 76). `μ` is the Möbius function of the lattice of flats: `μ(X, X) = 1`, and `∑_{Y ⊆ Z ⊆ X} μ(X, Z) = 0` for flats `Y ⊊ X`.

```lean
def P2T1.IsMobius : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → (Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) ↦
  (∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → μ X X = 1) ∧
    ∀ (X Y : Submodule ℝ (B →₀ ℝ)),
      P2T1.IsFlat cs X →
        P2T1.IsFlat cs Y →
          Y ≤ X → Y ≠ X → ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X), μ X Z = 0
```

Uses: [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat).

## File `Library/StepsTwo/P2l1f.lean`

<a id="def-p2l2-hc"></a>
**`P2L2.hC`** (line 16). The Coxeter number `h`: `K` = the class of colour `true`, `J` = the class of colour `false`.

```lean
def P2L2.hC : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) ↦
  orderOf (PRINTBR.coxC χ)
```

Uses: [`PRINTBR.coxC`](VERIFY-DEFINITIONS-3.md#def-printbr-coxc), [`F16.Bicolouring`](VERIFY-DEFINITIONS.md#def-f16-bicolouring).

<a id="def-p2t1-chix"></a>
**`P2T1.chiX`** (line 155). `χ(X, t) = ∑_{Y ⊆ X} μ(X, Y) t^(dim Y)`, the sum over the flats `Y ⊆ X`.

```lean
def P2T1.chiX : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      CoxeterSystem M W → (Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) → Submodule ℝ (B →₀ ℝ) → ℤ → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (X : Submodule ℝ (B →₀ ℝ)) (t : ℤ) ↦
  ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y ∧ Y ≤ X), μ X Y * t ^ Module.finrank ℝ ↥Y
```

Uses: [`P2T1.IsFlat`](VERIFY-DEFINITIONS-3.md#def-p2t1-isflat).

<a id="def-p2t1-cardn"></a>
**`P2T1.cardN`** (line 160). `|N(X)|`: the order of the setwise stabiliser of `X`.

```lean
def P2T1.cardN : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  ↑{u : W | Submodule.map ((F16.CoxeterSystem.geometricRepresentation cs) u) X = X}.ncard
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-p2t1-cardwx"></a>
**`P2T1.cardWX`** (line 164). `|W_X|`: the order of the pointwise stabiliser of `X`.

```lean
def P2T1.cardWX : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  ↑{u : W | ∀ x ∈ X, ((F16.CoxeterSystem.geometricRepresentation cs) u) x = x}.ncard
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY-DEFINITIONS.md#def-f16-coxetersystem-geometricrepresentation).

## File `Library/ThirdParty/TauCeti/Algebra/Category/GradedModuleCat/Basic.lean`

<a id="def-tauceti-gradedmodulecat"></a>
**`TauCeti.GradedModuleCat`** (line 66). The category of graded `𝒜`-modules: `A`-modules with an internal `ℤ`-grading by `k`-submodules on which `𝒜ᵢ` raises degrees by `i`.

```lean
structure TauCeti.GradedModuleCat.{v, uk, uA} {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) : Type (max (max uA uk) (v + 1))
number of parameters: 6
fields:
  TauCeti.GradedModuleCat.carrier : Type v
  TauCeti.GradedModuleCat.isAddCommGroup : AddCommGroup self.carrier
  TauCeti.GradedModuleCat.isModule : _root_.Module A self.carrier
  TauCeti.GradedModuleCat.isModuleBase : _root_.Module k self.carrier
  TauCeti.GradedModuleCat.isScalarTower : IsScalarTower k A self.carrier
  TauCeti.GradedModuleCat.grading : TauCeti.InternalGrading k self.carrier ℤ
  TauCeti.GradedModuleCat.gradedSMul : SetLike.GradedSMul 𝒜 (self.grading.piece ℤ)
constructor:
  TauCeti.GradedModuleCat.mk.{v, uk, uA} {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} (carrier : Type v) [isAddCommGroup : AddCommGroup carrier]
    [isModule : _root_.Module A carrier] [isModuleBase : _root_.Module k carrier]
    [isScalarTower : IsScalarTower k A carrier] (grading : TauCeti.InternalGrading k carrier ℤ)
    [gradedSMul : SetLike.GradedSMul 𝒜 (grading.piece ℤ)] : TauCeti.GradedModuleCat 𝒜
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-tauceti-gradedmodulecat-hom"></a>
**`TauCeti.GradedModuleCat.Hom`** (line 97). A morphism of graded `𝒜`-modules: an `A`-linear map of degree zero.

```lean
structure TauCeti.GradedModuleCat.Hom.{v, uk, uA} {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} (M N : TauCeti.GradedModuleCat 𝒜) : Type v
number of parameters: 8
fields:
  TauCeti.GradedModuleCat.Hom.hom : M.carrier →ₗ[A] N.carrier
  TauCeti.GradedModuleCat.Hom.isHomogeneous : TauCeti.LinearMap.IsHomogeneous self.hom (M.grading.piece ℤ)
      (N.grading.piece ℤ) 0
constructor:
  TauCeti.GradedModuleCat.Hom.mk.{v, uk, uA} {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} {M N : TauCeti.GradedModuleCat 𝒜} (hom : M.carrier →ₗ[A] N.carrier)
    (isHomogeneous : TauCeti.LinearMap.IsHomogeneous hom (M.grading.piece ℤ) (N.grading.piece ℤ) 0) : M.Hom N
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat), [`TauCeti.LinearMap.IsHomogeneous`](VERIFY-DEFINITIONS-4.md#def-tauceti-linearmap-ishomogeneous).

<a id="def-tauceti-gradedmodulecat-instcategory"></a>
**`TauCeti.GradedModuleCat.instCategory`** (line 104). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instCategory.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] →
          {𝒜 : ℤ → Submodule k A} → CategoryTheory.Category.{v, max (max (v + 1) uA) uk} (TauCeti.GradedModuleCat 𝒜) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} ↦
  { Hom := TauCeti.GradedModuleCat.Hom,
    id := fun (M : TauCeti.GradedModuleCat 𝒜) ↦ { hom := LinearMap.id, isHomogeneous := ⋯ },
    comp := fun {X Y Z : TauCeti.GradedModuleCat 𝒜} (f : X.Hom Y) (g : Y.Hom Z) ↦
      { hom := g.hom ∘ₗ f.hom, isHomogeneous := ⋯ },
    id_comp := ⋯, comp_id := ⋯, assoc := ⋯ }
```

Uses: [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-ofhom"></a>
**`TauCeti.GradedModuleCat.ofHom`** (line 113). The morphism of graded modules given by an `A`-linear map of degree zero.

```lean
@[reducible] def TauCeti.GradedModuleCat.ofHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] →
          {𝒜 : ℤ → Submodule k A} →
            {M N : TauCeti.GradedModuleCat 𝒜} →
              (f : M.carrier →ₗ[A] N.carrier) →
                TauCeti.LinearMap.IsHomogeneous f (M.grading.piece ℤ) (N.grading.piece ℤ) 0 → (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} (f : M.carrier →ₗ[A] N.carrier)
    (hf : TauCeti.LinearMap.IsHomogeneous f (M.grading.piece ℤ) (N.grading.piece ℤ) 0) ↦
  { hom := f, isHomogeneous := hf }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.LinearMap.IsHomogeneous`](VERIFY-DEFINITIONS-4.md#def-tauceti-linearmap-ishomogeneous).

<a id="def-tauceti-gradedmodulecat-instzerohom"></a>
**`TauCeti.GradedModuleCat.instZeroHom`** (line 168). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instZeroHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → Zero (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  { zero := { hom := 0, isHomogeneous := ⋯ } }
```

Uses: [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-instaddhom"></a>
**`TauCeti.GradedModuleCat.instAddHom`** (line 171). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instAddHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → Add (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  { add := fun (f g : M ⟶ N) ↦ { hom := f.hom + g.hom, isHomogeneous := ⋯ } }
```

Uses: [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-instneghom"></a>
**`TauCeti.GradedModuleCat.instNegHom`** (line 174). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instNegHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → Neg (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  { neg := fun (f : M ⟶ N) ↦ { hom := -f.hom, isHomogeneous := ⋯ } }
```

Uses: [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-instsubhom"></a>
**`TauCeti.GradedModuleCat.instSubHom`** (line 177). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instSubHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → Sub (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  { sub := fun (f g : M ⟶ N) ↦ { hom := f.hom - g.hom, isHomogeneous := ⋯ } }
```

Uses: [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-instsmulnathom"></a>
**`TauCeti.GradedModuleCat.instSMulNatHom`** (line 180). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instSMulNatHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → SMul ℕ (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  { smul := fun (n : ℕ) (f : M ⟶ N) ↦ { hom := n • f.hom, isHomogeneous := ⋯ } }
```

Uses: [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-instsmulinthom"></a>
**`TauCeti.GradedModuleCat.instSMulIntHom`** (line 184). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instSMulIntHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → SMul ℤ (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  { smul := fun (n : ℤ) (f : M ⟶ N) ↦ { hom := n • f.hom, isHomogeneous := ⋯ } }
```

Uses: [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

<a id="def-tauceti-gradedmodulecat-instaddcommgrouphom"></a>
**`TauCeti.GradedModuleCat.instAddCommGroupHom`** (line 219). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instAddCommGroupHom.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → {M N : TauCeti.GradedModuleCat 𝒜} → AddCommGroup (M ⟶ N) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {M N : TauCeti.GradedModuleCat 𝒜} ↦
  Function.Injective.addCommGroup (fun (f : M ⟶ N) ↦ f.hom) ⋯ ⋯ ⋯ ⋯ ⋯ ⋯ ⋯
```

Uses: [`TauCeti.GradedModuleCat.instSMulNatHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instsmulnathom), [`TauCeti.GradedModuleCat.Hom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-hom), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat.instSubHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instsubhom), [`TauCeti.GradedModuleCat.instAddHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instaddhom), [`TauCeti.GradedModuleCat.instNegHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instneghom), [`TauCeti.GradedModuleCat.instZeroHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instzerohom), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat), [`TauCeti.GradedModuleCat.instSMulIntHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instsmulinthom).

<a id="def-tauceti-gradedmodulecat-instpreadditive"></a>
**`TauCeti.GradedModuleCat.instPreadditive`** (line 227). 

```lean
@[instance_reducible] def TauCeti.GradedModuleCat.instPreadditive.{v, uk, uA} : {k : Type uk} →
  {A : Type uA} →
    [inst : CommRing k] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra k A] → {𝒜 : ℤ → Submodule k A} → CategoryTheory.Preadditive (TauCeti.GradedModuleCat 𝒜) :=
fun {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} ↦
  { homGroup := inferInstance, add_comp := ⋯, comp_add := ⋯ }
```

Uses: [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.GradedModuleCat.instAddCommGroupHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instaddcommgrouphom), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Algebra/Defs.lean`

<a id="def-tauceti-iscurveddgalgebra"></a>
**`TauCeti.IsCurvedDGAlgebra`** (line 74). A curved differential graded algebra: an internally `ℤ`-graded `R`-algebra `𝒜` on a carrier `A`, an `R`-linear map `d` which raises degree by one and satisfies the graded Leibniz rule on a homogeneous left factor, and a curvature `w` of degree two killed by `d` such that `d (d a) = a * w - w * a`.

```lean
structure TauCeti.IsCurvedDGAlgebra.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) (w : A) : Prop
number of parameters: 9
fields:
  TauCeti.IsCurvedDGAlgebra.map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1)
  TauCeti.IsCurvedDGAlgebra.leibniz : ∀ {p : ℤ} {a : A},
      a ∈ 𝒜 p → ∀ (b : A), d (a * b) = d a * b + p.negOnePow • (a * d b)
  TauCeti.IsCurvedDGAlgebra.curvature_mem : w ∈ 𝒜 2
  TauCeti.IsCurvedDGAlgebra.sq_eq : ∀ (a : A), d (d a) = a * w - w * a
  TauCeti.IsCurvedDGAlgebra.map_curvature : d w = 0
constructor:
  TauCeti.IsCurvedDGAlgebra.mk.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    (map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1))
    (leibniz : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → ∀ (b : A), d (a * b) = d a * b + p.negOnePow • (a * d b))
    (curvature_mem : w ∈ 𝒜 2) (sq_eq : ∀ (a : A), d (d a) = a * w - w * a) (map_curvature : d w = 0) :
    TauCeti.IsCurvedDGAlgebra 𝒜 d w
```

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Biproduct.lean`

<a id="def-tauceti-curveddgrightmodulecat-prod"></a>
**`TauCeti.CurvedDGRightModuleCat.prod`** (line 71). The product curved right module has componentwise grading, action and differential.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.prod.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    [inst : CommRing R] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra R A] →
          {𝒜 : ℤ → Submodule R A} →
            [inst_3 : GradedAlgebra 𝒜] →
              {d : A →ₗ[R] A} →
                {w : A} →
                  {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                    TauCeti.CurvedDGRightModuleCat h →
                      TauCeti.CurvedDGRightModuleCat h → TauCeti.CurvedDGRightModuleCat h :=
fun {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h)
    (N : TauCeti.CurvedDGRightModuleCat h) ↦
  let G := (TauCeti.InternalGrading.ofDecomposition M.grading).prod (TauCeti.InternalGrading.ofDecomposition N.grading);
  { carrier := M.carrier × N.carrier, addCommGroup := Prod.instAddCommGroup, moduleBase := Prod.instModule,
    moduleOp := Prod.instModule, scalarTower := ⋯, grading := G.piece ℤ,
    decomposition := G.instDecompositionSubmodulePiece, gradedSMul := ⋯,
    differential := M.differential.prodMap N.differential, isCurvedDGRightModule := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.InternalGrading.prod`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-prod), [`TauCeti.InternalGrading.instDecompositionSubmodulePiece`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-instdecompositionsubmodulepiece), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/ClosedCategory.lean`

<a id="def-tauceti-curveddgrightmodulecat-closedhom"></a>
**`TauCeti.CurvedDGRightModuleCat.closedHom`** (line 45). The underlying right-linear map of a morphism in the closed degree-zero category.

```lean
def TauCeti.CurvedDGRightModuleCat.closedHom.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) →
                      M.carrier →ₗ[Aᵐᵒᵖ] N.carrier :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h}
    (f :
      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) ↦
  ↑↑((M.dgClosedHomEquivZeroCocycles N) f)
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.dgClosedHomEquivZeroCocycles`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dgclosedhomequivzerococycles), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.dgRightModuleCochains.curvedDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-curveddifferential).

<a id="def-tauceti-curveddgrightmodulecat-closedhomof"></a>
**`TauCeti.CurvedDGRightModuleCat.closedHomOf`** (line 73). Construct a closed morphism from a graded right-linear map commuting with differentials.

```lean
def TauCeti.CurvedDGRightModuleCat.closedHomOf.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (f : M.carrier →ₗ[Aᵐᵒᵖ] N.carrier) →
                      (∀ (p : ℤ), ∀ x ∈ M.grading p, f x ∈ N.grading p) →
                        (∀ (x : M.carrier), N.differential (f x) = f (M.differential x)) →
                          (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                            CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h} (f : M.carrier →ₗ[Aᵐᵒᵖ] N.carrier)
    (hf : ∀ (p : ℤ), ∀ x ∈ M.grading p, f x ∈ N.grading p)
    (hd : ∀ (x : M.carrier), N.differential (f x) = f (M.differential x)) ↦
  let c := ⟨f, ⋯⟩;
  (M.dgClosedHomEquivZeroCocycles N).symm ⟨c, ⋯⟩
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.dgClosedHomEquivZeroCocycles`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dgclosedhomequivzerococycles), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.dgRightModuleCochains.curvedDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-curveddifferential).

<a id="def-tauceti-curveddgrightmodulecat-closedisoof"></a>
**`TauCeti.CurvedDGRightModuleCat.closedIsoOf`** (line 157). A graded right-linear equivalence commuting with differentials is a closed isomorphism.

```lean
def TauCeti.CurvedDGRightModuleCat.closedIsoOf.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (e : M.carrier ≃ₗ[Aᵐᵒᵖ] N.carrier) →
                      (∀ (p : ℤ) (x : M.carrier), x ∈ M.grading p ↔ e x ∈ N.grading p) →
                        (∀ (x : M.carrier), N.differential (e x) = e (M.differential x)) →
                          (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ≅
                            CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h} (e : M.carrier ≃ₗ[Aᵐᵒᵖ] N.carrier)
    (he : ∀ (p : ℤ) (x : M.carrier), x ∈ M.grading p ↔ e x ∈ N.grading p)
    (hd : ∀ (x : M.carrier), N.differential (e x) = e (M.differential x)) ↦
  { hom := TauCeti.CurvedDGRightModuleCat.closedHomOf ↑e ⋯ hd,
    inv := TauCeti.CurvedDGRightModuleCat.closedHomOf ↑e.symm ⋯ ⋯, hom_inv_id := ⋯, inv_hom_id := ⋯ }
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.closedHomOf`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedhomof), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Cone/Basic.lean`

<a id="def-tauceti-curveddgrightmodulecat-conedifferential"></a>
**`TauCeti.CurvedDGRightModuleCat.coneDifferential`** (line 59). The cone differential uses the linear mapping-cone construction on the ground-ring maps.

```lean
def TauCeti.CurvedDGRightModuleCat.coneDifferential.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) →
                      M.carrier × N.carrier →ₗ[R] M.carrier × N.carrier :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h}
    (f :
      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) ↦
  M.differential.mappingCone N.differential (↑R (TauCeti.CurvedDGRightModuleCat.closedHom f))
```

Uses: [`TauCeti.CurvedDGRightModuleCat.closedHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedhom), [`LinearMap.mappingCone`](VERIFY-DEFINITIONS-3.md#def-linearmap-mappingcone), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra).

<a id="def-tauceti-curveddgrightmodulecat-cone"></a>
**`TauCeti.CurvedDGRightModuleCat.cone`** (line 69). The cone of a closed map, with grading `M[1] × N` and the original curvature.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.cone.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) →
                      TauCeti.CurvedDGRightModuleCat h :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h}
    (f :
      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) ↦
  let P := (M.shift 1).prod N;
  { carrier := M.carrier × N.carrier, addCommGroup := Prod.instAddCommGroup, moduleBase := P.moduleBase,
    moduleOp := Prod.instModule, scalarTower := ⋯, grading := P.grading, decomposition := P.decomposition,
    gradedSMul := ⋯, differential := TauCeti.CurvedDGRightModuleCat.coneDifferential f, isCurvedDGRightModule := ⋯ }
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.coneDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-conedifferential), [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.prod`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-prod).

<a id="def-tauceti-curveddgrightmodulecat-coneinclusion"></a>
**`TauCeti.CurvedDGRightModuleCat.coneInclusion`** (line 127). The closed inclusion of the codomain into its cone.

```lean
def TauCeti.CurvedDGRightModuleCat.coneInclusion.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (f :
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                          CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) →
                      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N ⟶
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
                          (TauCeti.CurvedDGRightModuleCat.cone f) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h}
    (f :
      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) ↦
  TauCeti.CurvedDGRightModuleCat.closedHomOf (LinearMap.inr Aᵐᵒᵖ M.carrier N.carrier) ⋯ ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.closedHomOf`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedhomof), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.cone`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-cone).

<a id="def-tauceti-curveddgrightmodulecat-coneprojection"></a>
**`TauCeti.CurvedDGRightModuleCat.coneProjection`** (line 139). The closed projection from the cone to the cohomological shift of its domain.

```lean
def TauCeti.CurvedDGRightModuleCat.coneProjection.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  {M N : TauCeti.CurvedDGRightModuleCat h} →
                    (f :
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                          CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) →
                      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
                          (TauCeti.CurvedDGRightModuleCat.cone f) ⟶
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M.shift 1) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {M N : TauCeti.CurvedDGRightModuleCat h}
    (f :
      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) ↦
  TauCeti.CurvedDGRightModuleCat.closedHomOf (LinearMap.fst Aᵐᵒᵖ M.carrier N.carrier) ⋯ ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.closedHomOf`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedhomof), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.cone`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-cone).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/DGCategory.lean`

<a id="def-tauceti-curveddgrightmodulecat-homcomplexdata"></a>
**`TauCeti.CurvedDGRightModuleCat.homComplexData`** (line 113). The explicit Hom-complex data of the differential graded category of curved right modules over `h`: the Hom complex from `M` to `N` is `TauCeti.curvedDGRightModuleHomComplex`, composition of homogeneous cochains is composition of the underlying maps, in Keller's order, and the identity is the identity cochain.

```lean
def TauCeti.CurvedDGRightModuleCat.homComplexData.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} → TauCeti.DGCategoryData R (TauCeti.CurvedDGRightModuleCat h) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  TauCeti.DGCategoryData.ofKeller
    (fun (M N : TauCeti.CurvedDGRightModuleCat h) ↦ TauCeti.curvedDGRightModuleHomComplex ⋯ ⋯)
    (fun {x x_1 x_2 : TauCeti.CurvedDGRightModuleCat h} (x_3 x_4 x_5 : ℤ) (hqp : x_3 + x_4 = x_5) ↦
      LinearMap.mk₂ R
        (fun (g : ↑((TauCeti.curvedDGRightModuleHomComplex ⋯ ⋯).X x_3))
            (f : ↑((TauCeti.curvedDGRightModuleHomComplex ⋯ ⋯).X x_4)) ↦
          TauCeti.dgRightModuleCochains.comp g f hqp)
        ⋯ ⋯ ⋯ ⋯)
    (fun (M : TauCeti.CurvedDGRightModuleCat h) ↦ TauCeti.dgRightModuleCochains.id) ⋯ ⋯ ⋯ ⋯
```

Uses: [`TauCeti.curvedDGRightModuleHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulehomcomplex), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.dgRightModuleCochains.id`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-id), [`TauCeti.DGCategoryData.ofKeller`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata-ofkeller), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGCategoryData`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata), [`TauCeti.dgRightModuleCochains.comp`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-comp).

<a id="def-tauceti-curveddgrightmodulecat-instdgcategory"></a>
**`TauCeti.CurvedDGRightModuleCat.instDGCategory`** (line 148). The differential graded category of curved differential graded right modules over `h`.

```lean
@[instance_reducible] def TauCeti.CurvedDGRightModuleCat.instDGCategory.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} → TauCeti.DGCategory R (TauCeti.CurvedDGRightModuleCat h) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  TauCeti.CurvedDGRightModuleCat.homComplexData.toDGCategory
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgcategory), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.DGCategoryData.toDGCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcategorydata-todgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.homComplexData`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homcomplexdata).

<a id="def-tauceti-curveddgrightmodulecat-dghomlinearequivcochains"></a>
**`TauCeti.CurvedDGRightModuleCat.dgHomLinearEquivCochains`** (line 160). Homogeneous morphisms of the differential graded category, identified with right-module cochains through the equality of their Hom complexes.

```lean
def TauCeti.CurvedDGRightModuleCat.dgHomLinearEquivCochains.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (M N : TauCeti.CurvedDGRightModuleCat h) →
                    (n : ℤ) → TauCeti.DGHom R n M N ≃ₗ[R] ↥(TauCeti.dgRightModuleCochains n) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M N : TauCeti.CurvedDGRightModuleCat h) (n : ℤ) ↦
  (CategoryTheory.eqToIso ⋯).toLinearEquiv
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.curvedDGRightModuleHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulehomcomplex), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghom), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-curveddgrightmodulecat-dgclosedhomequivzerococycles"></a>
**`TauCeti.CurvedDGRightModuleCat.dgClosedHomEquivZeroCocycles`** (line 270). Morphisms of the closed degree-zero category of curved right modules are the zero-cocycles of the curved Hom complex.

```lean
def TauCeti.CurvedDGRightModuleCat.dgClosedHomEquivZeroCocycles.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (M N : TauCeti.CurvedDGRightModuleCat h) →
                    (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) ≃
                      ↥(TauCeti.dgRightModuleCochains.curvedDifferential 0).ker :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M N : TauCeti.CurvedDGRightModuleCat h) ↦
  (TauCeti.dgClosedHomEquiv R (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)
        (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)).trans
    ((LinearEquiv.ofEq (TauCeti.dgCycles R M N)
            (Submodule.comap (↑(M.dgHomLinearEquivCochains N 0))
              (TauCeti.dgRightModuleCochains.curvedDifferential 0).ker)
            ⋯).trans
        ((M.dgHomLinearEquivCochains N 0).ofSubmodule'
          (TauCeti.dgRightModuleCochains.curvedDifferential 0).ker)).toEquiv
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghom), [`TauCeti.CurvedDGRightModuleCat.dgHomLinearEquivCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dghomlinearequivcochains), [`TauCeti.dgCycles`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgcycles), [`TauCeti.dgRightModuleCochains.curvedDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-curveddifferential), [`TauCeti.dgClosedHomEquiv`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedhomequiv), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghomcomplex).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Defs.lean`

<a id="def-tauceti-iscurveddgrightmodule"></a>
**`TauCeti.IsCurvedDGRightModule`** (line 73). A curved differential graded right module over the curved differential graded algebra `(𝒜, d, w)`.

```lean
structure TauCeti.IsCurvedDGRightModule.{uR, uA, uM} {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A]
  [Algebra R A] [AddCommGroup M] [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {d : A →ₗ[R] A} {w : A} [IsScalarTower R Aᵐᵒᵖ M] (h : TauCeti.IsCurvedDGAlgebra 𝒜 d w) (ℳ : ℤ → Submodule R M)
  [SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳ] [DirectSum.Decomposition ℳ]
  (dM : M →ₗ[R] M) : Prop
number of parameters: 19
fields:
  TauCeti.IsCurvedDGRightModule.isHomogeneous : TauCeti.LinearMap.IsHomogeneous dM ℳ ℳ 1
  TauCeti.IsCurvedDGRightModule.leibniz : ∀ {q : ℤ} {x : M},
      x ∈ ℳ q → ∀ (a : A), dM (MulOpposite.op a • x) = MulOpposite.op a • dM x + q.negOnePow • MulOpposite.op (d a) • x
  TauCeti.IsCurvedDGRightModule.sq_eq : ∀ (x : M), dM (dM x) = MulOpposite.op w • x
constructor:
  TauCeti.IsCurvedDGRightModule.mk.{uR, uA, uM} {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} [IsScalarTower R Aᵐᵒᵖ M] {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {ℳ : ℤ → Submodule R M}
    [SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳ] [DirectSum.Decomposition ℳ]
    {dM : M →ₗ[R] M} (isHomogeneous : TauCeti.LinearMap.IsHomogeneous dM ℳ ℳ 1)
    (leibniz :
      ∀ {q : ℤ} {x : M},
        x ∈ ℳ q →
          ∀ (a : A), dM (MulOpposite.op a • x) = MulOpposite.op a • dM x + q.negOnePow • MulOpposite.op (d a) • x)
    (sq_eq : ∀ (x : M), dM (dM x) = MulOpposite.op w • x) : TauCeti.IsCurvedDGRightModule h ℳ dM
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.LinearMap.IsHomogeneous`](VERIFY-DEFINITIONS-4.md#def-tauceti-linearmap-ishomogeneous), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition).

<a id="def-tauceti-curveddgrightmodulecat"></a>
**`TauCeti.CurvedDGRightModuleCat`** (line 150). A bundled curved differential graded right module over the curved differential graded algebra `h`.

```lean
structure TauCeti.CurvedDGRightModuleCat.{uR, uA, uM} {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A} (h : TauCeti.IsCurvedDGAlgebra 𝒜 d w) :
  Type (max (max uA (uM + 1)) uR)
number of parameters: 10
fields:
  TauCeti.CurvedDGRightModuleCat.carrier : Type uM
  TauCeti.CurvedDGRightModuleCat.addCommGroup : AddCommGroup self.carrier
  TauCeti.CurvedDGRightModuleCat.moduleBase : _root_.Module R self.carrier
  TauCeti.CurvedDGRightModuleCat.moduleOp : _root_.Module Aᵐᵒᵖ self.carrier
  TauCeti.CurvedDGRightModuleCat.scalarTower : IsScalarTower R Aᵐᵒᵖ self.carrier
  TauCeti.CurvedDGRightModuleCat.grading : ℤ → Submodule R self.carrier
  TauCeti.CurvedDGRightModuleCat.decomposition : DirectSum.Decomposition self.grading
  TauCeti.CurvedDGRightModuleCat.gradedSMul : SetLike.GradedSMul
      ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) self.grading
  TauCeti.CurvedDGRightModuleCat.differential : self.carrier →ₗ[R] self.carrier
  TauCeti.CurvedDGRightModuleCat.isCurvedDGRightModule : TauCeti.IsCurvedDGRightModule h self.grading self.differential
constructor:
  TauCeti.CurvedDGRightModuleCat.mk.{uR, uA, uM} {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A} {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w}
    (carrier : Type uM) [addCommGroup : AddCommGroup carrier] [moduleBase : _root_.Module R carrier]
    [moduleOp : _root_.Module Aᵐᵒᵖ carrier] [scalarTower : IsScalarTower R Aᵐᵒᵖ carrier]
    (grading : ℤ → Submodule R carrier) [decomposition : DirectSum.Decomposition grading]
    [gradedSMul : SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) grading]
    (differential : carrier →ₗ[R] carrier)
    (isCurvedDGRightModule : TauCeti.IsCurvedDGRightModule h grading differential) : TauCeti.CurvedDGRightModuleCat h
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`TauCeti.IsCurvedDGRightModule`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgrightmodule).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Exact.lean`

<a id="def-private-library-thirdparty-tauceti-algebra-homology-curved-module-right-exact-0-tauceti-curveddgrightmodulecat-gradedsplitconflationclass"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Homology.Curved.Module.Right.Exact.0.TauCeti.CurvedDGRightModuleCat.gradedSplitConflationClass`** (line 50). 

```lean
private def TauCeti.CurvedDGRightModuleCat.gradedSplitConflationClass.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  TauCeti.ConflationClass
                    (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                      (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  {
    Conflation :=
      fun
        (S :
          CategoryTheory.ShortComplex
            (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h))) ↦
      (TauCeti.ExactStructure.split
            (TauCeti.GradedModuleCat ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ))).Conflation
        (S.map TauCeti.CurvedDGRightModuleCat.forgetDifferential),
    isKernelCokernelPair := ⋯, isClosedUnderIsomorphisms := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass), [`TauCeti.GradedModuleCat.instPreadditive`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instpreadditive), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.ExactStructure.split`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-split), [`TauCeti.CurvedDGRightModuleCat.forgetDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-forgetdifferential), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat), [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure).

<a id="def-tauceti-curveddgrightmodulecat-gradedsplitexact"></a>
**`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`** (line 98). The exact structure whose conflations split as short complexes of graded right modules.

```lean
def TauCeti.CurvedDGRightModuleCat.gradedSplitExact.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  TauCeti.ExactStructure
                    (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                      (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  let __ConflationClass := TauCeti.CurvedDGRightModuleCat.gradedSplitConflationClass✝;
  { toConflationClass := __ConflationClass, isInflation_id := ⋯, isDeflation_id := ⋯, isInflation_comp := ⋯,
    isDeflation_comp := ⋯, hasPushouts_inflations := ⋯, isStableUnderCobaseChange_inflations := ⋯,
    hasPullbacks_deflations := ⋯, isStableUnderBaseChange_deflations := ⋯ }
```

Uses: [`TauCeti.ExactStructure`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`_private.Library.ThirdParty.TauCeti.Algebra.Homology.Curved.Module.Right.Exact.0.TauCeti.CurvedDGRightModuleCat.gradedSplitConflationClass`](VERIFY-DEFINITIONS-3.md#def-private-library-thirdparty-tauceti-algebra-homology-curved-module-right-exact-0-tauceti-curveddgrightmodulecat-gradedsplitconflationclass), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.ConflationClass`](VERIFY-DEFINITIONS-4.md#def-tauceti-conflationclass).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Frobenius.lean`

<a id="def-tauceti-curveddgrightmodulecat-coneidentityinjectivepresentation"></a>
**`TauCeti.CurvedDGRightModuleCat.coneIdentityInjectivePresentation`** (line 132). The injective presentation `M → Cone(id M) → M[1]`.

```lean
def TauCeti.CurvedDGRightModuleCat.coneIdentityInjectivePresentation.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (M : TauCeti.CurvedDGRightModuleCat h) →
                    TauCeti.CurvedDGRightModuleCat.gradedSplitExact.InjectivePresentation
                      (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h) ↦
  {
    I :=
      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        (TauCeti.CurvedDGRightModuleCat.cone
          (CategoryTheory.CategoryStruct.id (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M))),
    K := CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M.shift 1),
    i :=
      TauCeti.CurvedDGRightModuleCat.coneInclusion
        (CategoryTheory.CategoryStruct.id (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)),
    p :=
      TauCeti.CurvedDGRightModuleCat.coneProjection
        (CategoryTheory.CategoryStruct.id (CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)),
    zero := ⋯, conflation := ⋯, isInjective := ⋯ }
```

Uses: [`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitexact), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.coneInclusion`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-coneinclusion), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.coneProjection`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-coneprojection), [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.CurvedDGRightModuleCat.cone`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-cone).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Graded.lean`

<a id="def-tauceti-curveddgrightmodulecat-togradedmodulecat"></a>
**`TauCeti.CurvedDGRightModuleCat.toGradedModuleCat`** (line 50). The underlying graded right module, viewed as a graded module over the opposite algebra.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.toGradedModuleCat.{uR, uA, uM} : {R : Type uR} →
  {A : Type uA} →
    [inst : CommRing R] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra R A] →
          {𝒜 : ℤ → Submodule R A} →
            [inst_3 : GradedAlgebra 𝒜] →
              {d : A →ₗ[R] A} →
                {w : A} →
                  {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                    TauCeti.CurvedDGRightModuleCat h →
                      TauCeti.GradedModuleCat ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) :=
fun {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h) ↦
  { carrier := M.carrier, isAddCommGroup := M.addCommGroup, isModule := M.moduleOp, isModuleBase := M.moduleBase,
    isScalarTower := ⋯, grading := TauCeti.InternalGrading.ofDecomposition M.grading, gradedSMul := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition).

<a id="def-tauceti-curveddgrightmodulecat-forgetdifferential"></a>
**`TauCeti.CurvedDGRightModuleCat.forgetDifferential`** (line 74). Forget the differential of a curved module and the closedness of a degree-zero map.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.forgetDifferential.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  CategoryTheory.Functor
                    (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                      (TauCeti.CurvedDGRightModuleCat h))
                    (TauCeti.GradedModuleCat ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  {
    obj :=
      fun (M : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) ↦
      (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) M).toGradedModuleCat,
    map :=
      fun {X Y : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)}
        (f : X ⟶ Y) ↦
      TauCeti.GradedModuleCat.ofHom (TauCeti.CurvedDGRightModuleCat.closedHom f) ⋯,
    map_id := ⋯, map_comp := ⋯ }
```

Uses: [`TauCeti.CurvedDGRightModuleCat.closedHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedhom), [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.GradedModuleCat.instCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-instcategory), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.toGradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-togradedmodulecat), [`TauCeti.GradedModuleCat.ofHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat-ofhom), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`TauCeti.GradedModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-gradedmodulecat).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/HomComplex.lean`

<a id="def-tauceti-dgrightmodulecochains-curveddifferential"></a>
**`TauCeti.dgRightModuleCochains.curvedDifferential`** (line 90). The differential on homogeneous right-module cochains between two curved differential graded right modules over the same curved algebra: the graded commutator with the two module differentials.

```lean
def TauCeti.dgRightModuleCochains.curvedDifferential.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      {N : Type uN} →
        [inst : CommRing R] →
          [inst_1 : Ring A] →
            [inst_2 : Algebra R A] →
              [inst_3 : AddCommGroup M] →
                [inst_4 : _root_.Module R M] →
                  [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                    [inst_6 : IsScalarTower R Aᵐᵒᵖ M] →
                      [inst_7 : AddCommGroup N] →
                        [inst_8 : _root_.Module R N] →
                          [inst_9 : _root_.Module Aᵐᵒᵖ N] →
                            [inst_10 : IsScalarTower R Aᵐᵒᵖ N] →
                              {𝒜 : ℤ → Submodule R A} →
                                [inst_11 : GradedAlgebra 𝒜] →
                                  {d : A →ₗ[R] A} →
                                    {w : A} →
                                      {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                                        {ℳ : ℤ → Submodule R M} →
                                          [inst_12 :
                                              SetLike.GradedSMul
                                                ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳ] →
                                            [inst_13 : DirectSum.Decomposition ℳ] →
                                              {dM : M →ₗ[R] M} →
                                                {ℳN : ℤ → Submodule R N} →
                                                  [inst_14 :
                                                      SetLike.GradedSMul
                                                        ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ)
                                                        ℳN] →
                                                    [inst_15 : DirectSum.Decomposition ℳN] →
                                                      {dN : N →ₗ[R] N} →
                                                        {hM : TauCeti.IsCurvedDGRightModule h ℳ dM} →
                                                          {hN : TauCeti.IsCurvedDGRightModule h ℳN dN} →
                                                            (p : ℤ) →
                                                              ↥(TauCeti.dgRightModuleCochains p) →ₗ[R]
                                                                ↥(TauCeti.dgRightModuleCochains (p + 1)) :=
fun {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
    [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [_root_.Module R N]
    [_root_.Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {ℳ : ℤ → Submodule R M}
    [SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳ] [DirectSum.Decomposition ℳ]
    {dM : M →ₗ[R] M} {ℳN : ℤ → Submodule R N}
    [SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳN] [DirectSum.Decomposition ℳN]
    {dN : N →ₗ[R] N} {hM : TauCeti.IsCurvedDGRightModule h ℳ dM} {hN : TauCeti.IsCurvedDGRightModule h ℳN dN} (p : ℤ) ↦
  TauCeti.dgRightModuleCochains.gradedCommutator ⋯ ⋯ ⋯ ⋯ p
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.IsCurvedDGRightModule`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgrightmodule), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`TauCeti.dgRightModuleCochains.gradedCommutator`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-gradedcommutator).

<a id="def-tauceti-curveddgrightmodulehomcomplex"></a>
**`TauCeti.curvedDGRightModuleHomComplex`** (line 153). The Hom complex between two curved differential graded right modules over the same curved algebra.

```lean
def TauCeti.curvedDGRightModuleHomComplex.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      {N : Type uN} →
        [inst : CommRing R] →
          [inst_1 : Ring A] →
            [inst_2 : Algebra R A] →
              [inst_3 : AddCommGroup M] →
                [inst_4 : _root_.Module R M] →
                  [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                    [inst_6 : IsScalarTower R Aᵐᵒᵖ M] →
                      [inst_7 : AddCommGroup N] →
                        [inst_8 : _root_.Module R N] →
                          [inst_9 : _root_.Module Aᵐᵒᵖ N] →
                            [inst_10 : IsScalarTower R Aᵐᵒᵖ N] →
                              {𝒜 : ℤ → Submodule R A} →
                                [inst_11 : GradedAlgebra 𝒜] →
                                  {d : A →ₗ[R] A} →
                                    {w : A} →
                                      {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                                        {ℳ : ℤ → Submodule R M} →
                                          [inst_12 :
                                              SetLike.GradedSMul
                                                ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳ] →
                                            [inst_13 : DirectSum.Decomposition ℳ] →
                                              {dM : M →ₗ[R] M} →
                                                {ℳN : ℤ → Submodule R N} →
                                                  [inst_14 :
                                                      SetLike.GradedSMul
                                                        ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ)
                                                        ℳN] →
                                                    [inst_15 : DirectSum.Decomposition ℳN] →
                                                      {dN : N →ₗ[R] N} →
                                                        TauCeti.IsCurvedDGRightModule h ℳ dM →
                                                          TauCeti.IsCurvedDGRightModule h ℳN dN →
                                                            CochainComplex (ModuleCat R) ℤ :=
fun {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
    [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [_root_.Module R N]
    [_root_.Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} {ℳ : ℤ → Submodule R M}
    [SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳ] [DirectSum.Decomposition ℳ]
    {dM : M →ₗ[R] M} {ℳN : ℤ → Submodule R N}
    [SetLike.GradedSMul ((TauCeti.InternalGrading.ofDecomposition 𝒜).opposite.piece ℤ) ℳN] [DirectSum.Decomposition ℳN]
    {dN : N →ₗ[R] N} (hM : TauCeti.IsCurvedDGRightModule h ℳ dM) (hN : TauCeti.IsCurvedDGRightModule h ℳN dN) ↦
  CochainComplex.of (fun (p : ℤ) ↦ ↧↥(TauCeti.dgRightModuleCochains p))
    (fun (p : ℤ) ↦ ModuleCat.ofHom (TauCeti.dgRightModuleCochains.curvedDifferential p)) ⋯
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.opposite`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-opposite), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`TauCeti.dgRightModuleCochains.curvedDifferential`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains-curveddifferential), [`TauCeti.IsCurvedDGRightModule`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgrightmodule).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Shift.lean`

<a id="def-tauceti-curveddgrightmodulecat-shift"></a>
**`TauCeti.CurvedDGRightModuleCat.shift`** (line 53). The cohomological shift: `M[n]ᵖ = Mᵖ⁺ⁿ`, with differential `(-1)^n dM` and unchanged right action and curvature.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.shift.{uR, uA, uM} : {R : Type uR} →
  {A : Type uA} →
    [inst : CommRing R] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra R A] →
          {𝒜 : ℤ → Submodule R A} →
            [inst_3 : GradedAlgebra 𝒜] →
              {d : A →ₗ[R] A} →
                {w : A} →
                  {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                    TauCeti.CurvedDGRightModuleCat h → ℤ → TauCeti.CurvedDGRightModuleCat h :=
fun {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h) (n : ℤ) ↦
  let G := (TauCeti.InternalGrading.ofDecomposition M.grading).shift n;
  { carrier := M.carrier, addCommGroup := M.addCommGroup, moduleBase := M.moduleBase, moduleOp := M.moduleOp,
    scalarTower := ⋯, grading := G.piece ℤ, decomposition := G.instDecompositionSubmodulePiece, gradedSMul := ⋯,
    differential := TauCeti.negOnePowCast R n • M.differential, isCurvedDGRightModule := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.InternalGrading.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-shift), [`TauCeti.InternalGrading.instDecompositionSubmodulePiece`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-instdecompositionsubmodulepiece), [`TauCeti.negOnePowCast`](VERIFY-DEFINITIONS-3.md#def-tauceti-negonepowcast), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition).

<a id="def-tauceti-curveddgrightmodulecat-shiftcochain"></a>
**`TauCeti.CurvedDGRightModuleCat.shiftCochain`** (line 103). The shift on degree-`p` cochains, with the sign `(-1)^(n * p)` that makes it commute with the Hom differential.

```lean
def TauCeti.CurvedDGRightModuleCat.shiftCochain.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    [inst : CommRing R] →
      [inst_1 : Ring A] →
        [inst_2 : Algebra R A] →
          {𝒜 : ℤ → Submodule R A} →
            [inst_3 : GradedAlgebra 𝒜] →
              {d : A →ₗ[R] A} →
                {w : A} →
                  {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                    (M : TauCeti.CurvedDGRightModuleCat h) →
                      (N : TauCeti.CurvedDGRightModuleCat h) →
                        (n p : ℤ) → ↥(TauCeti.dgRightModuleCochains p) →ₗ[R] ↥(TauCeti.dgRightModuleCochains p) :=
fun {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h)
    (N : TauCeti.CurvedDGRightModuleCat h) (n p : ℤ) ↦
  id
    (LinearMap.codRestrict (TauCeti.dgRightModuleCochains p)
      (TauCeti.negOnePowCast R (n * p) • (TauCeti.dgRightModuleCochains p).subtype) ⋯)
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.InternalGrading.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-shift), [`TauCeti.negOnePowCast`](VERIFY-DEFINITIONS-3.md#def-tauceti-negonepowcast), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition).

<a id="def-tauceti-curveddgrightmodulecat-shiftdgmap"></a>
**`TauCeti.CurvedDGRightModuleCat.shiftDGMap`** (line 203). The action of the shift on homogeneous morphisms of the existing DG category.

```lean
def TauCeti.CurvedDGRightModuleCat.shiftDGMap.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (n p : ℤ) →
                    {M N : TauCeti.CurvedDGRightModuleCat h} →
                      TauCeti.DGHom R p M N →ₗ[R] TauCeti.DGHom R p (M.shift n) (N.shift n) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (n p : ℤ) {M N : TauCeti.CurvedDGRightModuleCat h} ↦
  ↑((M.shift n).dgHomLinearEquivCochains (N.shift n) p).symm ∘ₗ
    M.shiftCochain N n p ∘ₗ ↑(M.dgHomLinearEquivCochains N p)
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghom), [`TauCeti.CurvedDGRightModuleCat.dgHomLinearEquivCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dghomlinearequivcochains), [`TauCeti.CurvedDGRightModuleCat.shiftCochain`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shiftcochain), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-curveddgrightmodulecat-dgshiftfunctor"></a>
**`TauCeti.CurvedDGRightModuleCat.dgShiftFunctor`** (line 239). The cohomological shift as a DG endofunctor of curved right modules.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.dgShiftFunctor.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  ℤ →
                    CategoryTheory.EnrichedFunctor (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)
                      (TauCeti.CurvedDGRightModuleCat h) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (n : ℤ) ↦
  CategoryTheory.EnrichedFunctor.ofDGMap (fun (M : TauCeti.CurvedDGRightModuleCat h) ↦ M.shift n)
    (fun {M N : TauCeti.CurvedDGRightModuleCat h} (p : ℤ) ↦ TauCeti.CurvedDGRightModuleCat.shiftDGMap n p) ⋯ ⋯ ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat.shiftDGMap`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shiftdgmap), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghom), [`CategoryTheory.EnrichedFunctor.ofDGMap`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-ofdgmap).

<a id="def-tauceti-curveddgrightmodulecat-closedshiftfunctor"></a>
**`TauCeti.CurvedDGRightModuleCat.closedShiftFunctor`** (line 262). The cohomological shift on the closed degree-zero category of curved modules.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.closedShiftFunctor.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  ℤ →
                    CategoryTheory.Functor
                      (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                        (TauCeti.CurvedDGRightModuleCat h))
                      (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                        (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (n : ℤ) ↦
  (TauCeti.CurvedDGRightModuleCat.dgShiftFunctor n).forget
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.dgShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dgshiftfunctor).

<a id="def-tauceti-curveddgrightmodulecat-closedshiftzeroiso"></a>
**`TauCeti.CurvedDGRightModuleCat.closedShiftZeroIso`** (line 301). A module shifted by zero is canonically isomorphic to the original module.

```lean
def TauCeti.CurvedDGRightModuleCat.closedShiftZeroIso.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (M : TauCeti.CurvedDGRightModuleCat h) →
                    CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M.shift 0) ≅
                      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h) ↦
  TauCeti.CurvedDGRightModuleCat.closedIsoOf (LinearEquiv.refl Aᵐᵒᵖ M.carrier) ⋯ ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat.closedIsoOf`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedisoof), [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra).

<a id="def-tauceti-curveddgrightmodulecat-closedshiftaddiso"></a>
**`TauCeti.CurvedDGRightModuleCat.closedShiftAddIso`** (line 309). Successive cohomological shifts add their amounts.

```lean
def TauCeti.CurvedDGRightModuleCat.closedShiftAddIso.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (M : TauCeti.CurvedDGRightModuleCat h) →
                    (n m : ℤ) →
                      CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M.shift (n + m)) ≅
                        CategoryTheory.ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((M.shift n).shift m) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (M : TauCeti.CurvedDGRightModuleCat h) (n m : ℤ) ↦
  TauCeti.CurvedDGRightModuleCat.closedIsoOf (LinearEquiv.refl Aᵐᵒᵖ M.carrier) ⋯ ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat.closedIsoOf`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedisoof), [`TauCeti.CurvedDGRightModuleCat.shift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-shift), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra).

<a id="def-tauceti-curveddgrightmodulecat-closedshiftfunctorzeroiso"></a>
**`TauCeti.CurvedDGRightModuleCat.closedShiftFunctorZeroIso`** (line 346). Shifting closed modules by zero is naturally isomorphic to the identity.

```lean
def TauCeti.CurvedDGRightModuleCat.closedShiftFunctorZeroIso.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  TauCeti.CurvedDGRightModuleCat.closedShiftFunctor 0 ≅
                    CategoryTheory.Functor.id
                      (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                        (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  CategoryTheory.NatIso.ofComponents
    (fun (M : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) ↦
      (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) M).closedShiftZeroIso)
    ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.closedShiftZeroIso`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftzeroiso), [`TauCeti.CurvedDGRightModuleCat.closedShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftfunctor).

<a id="def-tauceti-curveddgrightmodulecat-closedshiftfunctoraddiso"></a>
**`TauCeti.CurvedDGRightModuleCat.closedShiftFunctorAddIso`** (line 358). The addition comparisons are natural in closed morphisms.

```lean
def TauCeti.CurvedDGRightModuleCat.closedShiftFunctorAddIso.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  (n m : ℤ) →
                    TauCeti.CurvedDGRightModuleCat.closedShiftFunctor (n + m) ≅
                      (TauCeti.CurvedDGRightModuleCat.closedShiftFunctor n).comp
                        (TauCeti.CurvedDGRightModuleCat.closedShiftFunctor m) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (n m : ℤ) ↦
  CategoryTheory.NatIso.ofComponents
    (fun (M : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) ↦
      (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) M).closedShiftAddIso n m)
    ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.closedShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftfunctor), [`TauCeti.CurvedDGRightModuleCat.closedShiftAddIso`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftaddiso).

<a id="def-tauceti-curveddgrightmodulecat-insthasshiftforgetenrichmentcochaincomplexmodulecatint"></a>
**`TauCeti.CurvedDGRightModuleCat.instHasShiftForgetEnrichmentCochainComplexModuleCatInt`** (line 413). The cohomological shifts form a coherent integer shift on the closed category.

```lean
@[instance_reducible] def TauCeti.CurvedDGRightModuleCat.instHasShiftForgetEnrichmentCochainComplexModuleCatInt.{u} : {R
    A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  CategoryTheory.HasShift
                    (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                      (TauCeti.CurvedDGRightModuleCat h))
                    ℤ :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  CategoryTheory.hasShiftMk
    (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) ℤ
    { F := TauCeti.CurvedDGRightModuleCat.closedShiftFunctor,
      zero := TauCeti.CurvedDGRightModuleCat.closedShiftFunctorZeroIso,
      add := TauCeti.CurvedDGRightModuleCat.closedShiftFunctorAddIso, assoc_hom_app := ⋯, zero_add_hom_app := ⋯,
      add_zero_hom_app := ⋯ }
```

Uses: [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.closedShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftfunctor), [`TauCeti.CurvedDGRightModuleCat.closedShiftFunctorAddIso`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftfunctoraddiso), [`TauCeti.CurvedDGRightModuleCat.closedShiftFunctorZeroIso`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-closedshiftfunctorzeroiso).

<a id="def-tauceti-curveddgrightmodulecat-homotopyshiftfunctor"></a>
**`TauCeti.CurvedDGRightModuleCat.homotopyShiftFunctor`** (line 447). The cohomological shift on the existing curved homotopy category.

```lean
@[implicit_reducible] def TauCeti.CurvedDGRightModuleCat.homotopyShiftFunctor.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  ℤ →
                    CategoryTheory.Functor (TauCeti.DGHomotopyCategory R (TauCeti.CurvedDGRightModuleCat h))
                      (TauCeti.DGHomotopyCategory R (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} (n : ℤ) ↦
  (TauCeti.CurvedDGRightModuleCat.dgShiftFunctor n).mapDGHomotopyCategory
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.dgShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dgshiftfunctor), [`CategoryTheory.EnrichedFunctor.mapDGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-mapdghomotopycategory).

<a id="def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint"></a>
**`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`** (line 487). The integer shifts descend to the existing homotopy category, with coherence supplied by Mathlib's induced-shift construction.

```lean
@[instance_reducible] def TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  CategoryTheory.HasShift (TauCeti.DGHomotopyCategory R (TauCeti.CurvedDGRightModuleCat h)) ℤ :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  CategoryTheory.HasShift.induced (TauCeti.dgClosedToHomotopy R) ℤ TauCeti.CurvedDGRightModuleCat.homotopyShiftFunctor
    fun (n : ℤ) ↦ (TauCeti.CurvedDGRightModuleCat.dgShiftFunctor n).forgetCompDgClosedToHomotopyIso.symm
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.instHasShiftForgetEnrichmentCochainComplexModuleCatInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftforgetenrichmentcochaincomplexmodulecatint), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.dgClosedToHomotopy`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedtohomotopy), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.homotopyShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homotopyshiftfunctor), [`TauCeti.CurvedDGRightModuleCat.dgShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dgshiftfunctor), [`CategoryTheory.EnrichedFunctor.forgetCompDgClosedToHomotopyIso`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-forgetcompdgclosedtohomotopyiso), [`CategoryTheory.EnrichedFunctor.mapDGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-mapdghomotopycategory).

<a id="def-tauceti-curveddgrightmodulecat-instcommshiftforgetenrichmentcochaincomplexmodulecatintdghomotopycategorydgclosedtohomotopy"></a>
**`TauCeti.CurvedDGRightModuleCat.instCommShiftForgetEnrichmentCochainComplexModuleCatIntDGHomotopyCategoryDgClosedToHomotopy`** (line 494). The quotient functor commutes with the coherent integer shifts.

```lean
@[instance_reducible] def TauCeti.CurvedDGRightModuleCat.instCommShiftForgetEnrichmentCochainComplexModuleCatIntDGHomotopyCategoryDgClosedToHomotopy.{u} : {R
    A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} → {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} → (TauCeti.dgClosedToHomotopy R).CommShift ℤ :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  CategoryTheory.Functor.CommShift.ofInduced (TauCeti.dgClosedToHomotopy R) ℤ
    TauCeti.CurvedDGRightModuleCat.homotopyShiftFunctor fun (n : ℤ) ↦
    (TauCeti.CurvedDGRightModuleCat.dgShiftFunctor n).forgetCompDgClosedToHomotopyIso.symm
```

Uses: [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.instHasShiftForgetEnrichmentCochainComplexModuleCatInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftforgetenrichmentcochaincomplexmodulecatint), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.dgClosedToHomotopy`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedtohomotopy), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.CurvedDGRightModuleCat.homotopyShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-homotopyshiftfunctor), [`TauCeti.CurvedDGRightModuleCat.dgShiftFunctor`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-dgshiftfunctor), [`CategoryTheory.EnrichedFunctor.forgetCompDgClosedToHomotopyIso`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-forgetcompdgclosedtohomotopyiso), [`CategoryTheory.EnrichedFunctor.mapDGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-categorytheory-enrichedfunctor-mapdghomotopycategory).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Stable.lean`

<a id="def-tauceti-curveddgrightmodulecat-gradedsplitstabletohomotopy"></a>
**`TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy`** (line 66). The canonical additive comparison from the graded-split stable category to the existing curved homotopy category.

```lean
def TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  CategoryTheory.Functor TauCeti.CurvedDGRightModuleCat.gradedSplitExact.ProjectiveStableCategory
                    (TauCeti.DGHomotopyCategory R (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  TauCeti.CurvedDGRightModuleCat.gradedSplitExact.projectiveStableIdeal.lift (TauCeti.dgClosedToHomotopy R) ⋯
```

Uses: [`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitexact), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.dgClosedToHomotopy`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedtohomotopy), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.MorphismIdeal.lift`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-lift).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Suspension.lean`

<a id="def-tauceti-curveddgrightmodulecat-gradedsplitstablesuspensionisoshift"></a>
**`TauCeti.CurvedDGRightModuleCat.gradedSplitStableSuspensionIsoShift`** (line 111). Stable suspension of curved right modules is the cohomological shift.

```lean
def TauCeti.CurvedDGRightModuleCat.gradedSplitStableSuspensionIsoShift.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  TauCeti.CurvedDGRightModuleCat.gradedSplitExact.projectiveStableFunctor.comp ⋯.stableSuspension ≅
                    (CategoryTheory.shiftFunctor
                          (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
                            (TauCeti.CurvedDGRightModuleCat h))
                          1).comp
                      TauCeti.CurvedDGRightModuleCat.gradedSplitExact.projectiveStableFunctor :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  ⋯.stableSuspensionIsoOfPresentations
    (CategoryTheory.shiftFunctor
      (CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) 1)
    (fun (X : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) ↦
      (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) X).coneIdentityInjectivePresentation)
    (fun (x : CategoryTheory.ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (TauCeti.CurvedDGRightModuleCat h)) ↦
      CategoryTheory.Iso.refl
        (TauCeti.CurvedDGRightModuleCat.gradedSplitExact.projectiveStableFunctor.obj
          (CategoryTheory.ForgetEnrichment.to (CochainComplex (ModuleCat R) ℤ) x).coneIdentityInjectivePresentation.K))
    ⋯
```

Uses: [`TauCeti.ExactStructure.InjectivePresentation`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-injectivepresentation), [`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitexact), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.instHasShiftForgetEnrichmentCochainComplexModuleCatInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftforgetenrichmentcochaincomplexmodulecatint), [`TauCeti.ExactStructure.IsFrobenius.stableSuspensionIsoOfPresentations`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspensionisoofpresentations), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.ExactStructure.projectiveStableFunctor`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablefunctor), [`TauCeti.CurvedDGRightModuleCat.coneIdentityInjectivePresentation`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-coneidentityinjectivepresentation).

<a id="def-tauceti-curveddgrightmodulecat-stablesuspensioncompgradedsplitstabletohomotopyiso"></a>
**`TauCeti.CurvedDGRightModuleCat.stableSuspensionCompGradedSplitStableToHomotopyIso`** (line 154). The stable-to-homotopy comparison intertwines stable suspension with the shift by one on the curved homotopy category.

```lean
def TauCeti.CurvedDGRightModuleCat.stableSuspensionCompGradedSplitStableToHomotopyIso.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  ⋯.stableSuspension.comp TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy ≅
                    TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy.comp
                      (CategoryTheory.shiftFunctor (TauCeti.DGHomotopyCategory R (TauCeti.CurvedDGRightModuleCat h))
                        1) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  ⋯.stableSuspensionCompIsoOfFactorization ⋯ TauCeti.CurvedDGRightModuleCat.gradedSplitStableSuspensionIsoShift
    (CategoryTheory.Functor.commShiftIso (TauCeti.dgClosedToHomotopy R) 1)
```

Uses: [`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitexact), [`TauCeti.CurvedDGRightModuleCat.gradedSplitStableSuspensionIsoShift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitstablesuspensionisoshift), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.CurvedDGRightModuleCat.instCommShiftForgetEnrichmentCochainComplexModuleCatIntDGHomotopyCategoryDgClosedToHomotopy`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instcommshiftforgetenrichmentcochaincomplexmodulecatintdghomotopycategorydgclosedtohomotopy), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.CurvedDGRightModuleCat.instHasShiftForgetEnrichmentCochainComplexModuleCatInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftforgetenrichmentcochaincomplexmodulecatint), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.dgClosedToHomotopy`](VERIFY-DEFINITIONS-4.md#def-tauceti-dgclosedtohomotopy), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.ExactStructure.IsFrobenius.stableSuspensionCompIsoOfFactorization`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspensioncompisooffactorization), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.ExactStructure.IsFrobenius.stableSuspension`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablesuspension), [`TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitstabletohomotopy).

<a id="def-tauceti-curveddgrightmodulecat-gradedsplitstabletohomotopycommshift"></a>
**`TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopyCommShift`** (line 177). The comparison from the graded-split stable category to the curved homotopy category commutes with the shifts by `ℤ`: the one generated by stable suspension and the coherent cohomological shift.

```lean
@[instance_reducible] def TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopyCommShift.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy.CommShift ℤ :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  ⋯.commShiftOfIntertwiningStableSuspensionShift TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy
    TauCeti.CurvedDGRightModuleCat.stableSuspensionCompGradedSplitStableToHomotopyIso
```

Uses: [`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitexact), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.CurvedDGRightModuleCat.stableSuspensionCompGradedSplitStableToHomotopyIso`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-stablesuspensioncompgradedsplitstabletohomotopyiso), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.ExactStructure.projectiveStableIdeal`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestableideal), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.ExactStructure.IsFrobenius.commShiftOfIntertwiningStableSuspensionShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-commshiftofintertwiningstablesuspensionshift), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.MorphismIdeal.rel`](VERIFY-DEFINITIONS-4.md#def-tauceti-morphismideal-rel), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.ExactStructure.ProjectiveStableCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-projectivestablecategory), [`TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitstabletohomotopy), [`TauCeti.ExactStructure.IsFrobenius.stableHasShift`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-stablehasshift).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Curved/Module/Right/Triangulated.lean`

<a id="def-tauceti-curveddgrightmodulecat-homotopypretriangulated"></a>
**`TauCeti.CurvedDGRightModuleCat.homotopyPretriangulated`** (line 78). The curved homotopy category is pretriangulated: its distinguished triangles are the triangles isomorphic to images of Happel's distinguished triangles under the equivalence with the graded-split stable category.

```lean
@[instance_reducible] def TauCeti.CurvedDGRightModuleCat.homotopyPretriangulated.{u} : {R A : Type u} →
  [inst : CommRing R] →
    [inst_1 : Ring A] →
      [inst_2 : Algebra R A] →
        {𝒜 : ℤ → Submodule R A} →
          [inst_3 : GradedAlgebra 𝒜] →
            {d : A →ₗ[R] A} →
              {w : A} →
                {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} →
                  CategoryTheory.Pretriangulated (TauCeti.DGHomotopyCategory R (TauCeti.CurvedDGRightModuleCat h)) :=
fun {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
    {h : TauCeti.IsCurvedDGAlgebra 𝒜 d w} ↦
  ⋯.pretriangulatedOfCommShiftEquivalence TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy
    TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopyCommShift
```

Uses: [`TauCeti.CurvedDGRightModuleCat.gradedSplitExact`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitexact), [`TauCeti.DGHomotopyCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory), [`TauCeti.instPreadditiveDGClosedCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-instpreadditivedgclosedcategory), [`TauCeti.ExactStructure.IsFrobenius.pretriangulatedOfCommShiftEquivalence`](VERIFY-DEFINITIONS-4.md#def-tauceti-exactstructure-isfrobenius-pretriangulatedofcommshiftequivalence), [`TauCeti.CurvedDGRightModuleCat`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat), [`TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopyCommShift`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitstabletohomotopycommshift), [`TauCeti.CurvedDGRightModuleCat.instHasShiftDGHomotopyCategoryInt`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-insthasshiftdghomotopycategoryint), [`TauCeti.CurvedDGRightModuleCat.instDGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-instdgcategory), [`TauCeti.DGHomotopyCategory.instCategory`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instcategory), [`TauCeti.IsCurvedDGAlgebra`](VERIFY-DEFINITIONS-3.md#def-tauceti-iscurveddgalgebra), [`TauCeti.DGHomotopyCategory.instPreadditive`](VERIFY-DEFINITIONS-4.md#def-tauceti-dghomotopycategory-instpreadditive), [`TauCeti.CurvedDGRightModuleCat.gradedSplitStableToHomotopy`](VERIFY-DEFINITIONS-3.md#def-tauceti-curveddgrightmodulecat-gradedsplitstabletohomotopy).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/DG/Algebra/Defs.lean`

<a id="def-tauceti-isdgalgebra"></a>
**`TauCeti.IsDGAlgebra`** (line 198). A differential graded algebra: an internally `ℤ`-graded `R`-algebra `𝒜` on a carrier `A` together with an `R`-linear map `d` which raises degree by one, squares to zero, and satisfies the graded Leibniz rule on a homogeneous left factor.

```lean
structure TauCeti.IsDGAlgebra.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) : Prop
number of parameters: 8
fields:
  TauCeti.IsDGAlgebra.map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1)
  TauCeti.IsDGAlgebra.sq_zero : ∀ (a : A), d (d a) = 0
  TauCeti.IsDGAlgebra.leibniz : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → ∀ (b : A), d (a * b) = d a * b + p.negOnePow • (a * d b)
constructor:
  TauCeti.IsDGAlgebra.mk.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (map_mem : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1))
    (sq_zero : ∀ (a : A), d (d a) = 0)
    (leibniz : ∀ {p : ℤ} {a : A}, a ∈ 𝒜 p → ∀ (b : A), d (a * b) = d a * b + p.negOnePow • (a * d b)) :
    TauCeti.IsDGAlgebra 𝒜 d
```

## File `Library/ThirdParty/TauCeti/Algebra/Homology/DG/Module/Right/Composition.lean`

<a id="def-tauceti-dgrightmodulecochains-comp"></a>
**`TauCeti.dgRightModuleCochains.comp`** (line 69). Composition of homogeneous right-module cochains.

```lean
def TauCeti.dgRightModuleCochains.comp.{uR, uA, uM, uN, uP} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      {N : Type uN} →
        {P : Type uP} →
          [inst : CommRing R] →
            [inst_1 : Ring A] →
              [inst_2 : Algebra R A] →
                [inst_3 : AddCommGroup M] →
                  [inst_4 : _root_.Module R M] →
                    [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                      [inst_6 : IsScalarTower R Aᵐᵒᵖ M] →
                        [inst_7 : AddCommGroup N] →
                          [inst_8 : _root_.Module R N] →
                            [inst_9 : _root_.Module Aᵐᵒᵖ N] →
                              [inst_10 : IsScalarTower R Aᵐᵒᵖ N] →
                                [inst_11 : AddCommGroup P] →
                                  [inst_12 : _root_.Module R P] →
                                    [inst_13 : _root_.Module Aᵐᵒᵖ P] →
                                      [inst_14 : IsScalarTower R Aᵐᵒᵖ P] →
                                        {ℳ : ℤ → Submodule R M} →
                                          {ℳN : ℤ → Submodule R N} →
                                            {ℳP : ℤ → Submodule R P} →
                                              {p q j : ℤ} →
                                                ↥(TauCeti.dgRightModuleCochains p) →
                                                  ↥(TauCeti.dgRightModuleCochains q) →
                                                    p + q = j → ↥(TauCeti.dgRightModuleCochains j) :=
fun {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} {P : Type uP} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N]
    [_root_.Module R N] [_root_.Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] [AddCommGroup P] [_root_.Module R P]
    [_root_.Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P] {ℳ : ℤ → Submodule R M} {ℳN : ℤ → Submodule R N}
    {ℳP : ℤ → Submodule R P} {p q j : ℤ} (g : ↥(TauCeti.dgRightModuleCochains p))
    (f : ↥(TauCeti.dgRightModuleCochains q)) (hpq : p + q = j) ↦
  hpq ▸ ⟨↑g ∘ₗ ↑f, ⋯⟩
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains).

<a id="def-tauceti-dgrightmodulecochains-id"></a>
**`TauCeti.dgRightModuleCochains.id`** (line 148). The degree-zero identity cochain of a graded right module.

```lean
def TauCeti.dgRightModuleCochains.id.{uR, uA, uM} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      [inst : CommRing R] →
        [inst_1 : Ring A] →
          [inst_2 : Algebra R A] →
            [inst_3 : AddCommGroup M] →
              [inst_4 : _root_.Module R M] →
                [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                  [inst_6 : IsScalarTower R Aᵐᵒᵖ M] → {ℳ : ℤ → Submodule R M} → ↥(TauCeti.dgRightModuleCochains 0) :=
fun {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [_root_.Module R M]
    [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} ↦
  ⟨LinearMap.id, ⋯⟩
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/DG/Module/Right/Hom/Complex.lean`

<a id="def-tauceti-dgrightmodulecochains"></a>
**`TauCeti.dgRightModuleCochains`** (line 76). The `R`-submodule of right-module maps of degree `p` between two differential graded right modules.

```lean
def TauCeti.dgRightModuleCochains.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      {N : Type uN} →
        [inst : CommRing R] →
          [inst_1 : Ring A] →
            [inst_2 : Algebra R A] →
              [inst_3 : AddCommGroup M] →
                [inst_4 : _root_.Module R M] →
                  [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                    [IsScalarTower R Aᵐᵒᵖ M] →
                      [inst_7 : AddCommGroup N] →
                        [inst_8 : _root_.Module R N] →
                          [inst_9 : _root_.Module Aᵐᵒᵖ N] →
                            [inst_10 : IsScalarTower R Aᵐᵒᵖ N] →
                              {ℳ : ℤ → Submodule R M} → {ℳN : ℤ → Submodule R N} → ℤ → Submodule R (M →ₗ[Aᵐᵒᵖ] N) :=
fun {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
    [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [_root_.Module R N]
    [_root_.Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] {ℳ : ℤ → Submodule R M} {ℳN : ℤ → Submodule R N} (p : ℤ) ↦
  { carrier := {f : M →ₗ[Aᵐᵒᵖ] N | TauCeti.LinearMap.IsHomogeneous (↑R f) ℳ ℳN p}, add_mem' := ⋯, zero_mem' := ⋯,
    smul_mem' := ⋯ }
```

Uses: [`TauCeti.LinearMap.IsHomogeneous`](VERIFY-DEFINITIONS-4.md#def-tauceti-linearmap-ishomogeneous).

<a id="def-private-library-thirdparty-tauceti-algebra-homology-dg-module-right-hom-complex-0-tauceti-dgrightmodulecochains-gradedcommutatorlinearmap"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Homology.DG.Module.Right.Hom.Complex.0.TauCeti.dgRightModuleCochains.gradedCommutatorLinearMap`** (line 118). 

```lean
private def TauCeti.dgRightModuleCochains.gradedCommutatorLinearMap.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      {N : Type uN} →
        [inst : CommRing R] →
          [inst_1 : Ring A] →
            [inst_2 : Algebra R A] →
              [inst_3 : AddCommGroup M] →
                [inst_4 : _root_.Module R M] →
                  [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                    [inst_6 : IsScalarTower R Aᵐᵒᵖ M] →
                      [inst_7 : AddCommGroup N] →
                        [inst_8 : _root_.Module R N] →
                          [inst_9 : _root_.Module Aᵐᵒᵖ N] →
                            [inst_10 : IsScalarTower R Aᵐᵒᵖ N] →
                              {d : A →ₗ[R] A} →
                                {ℳ : ℤ → Submodule R M} →
                                  [DirectSum.Decomposition ℳ] →
                                    {dM : M →ₗ[R] M} →
                                      {ℳN : ℤ → Submodule R N} →
                                        {dN : N →ₗ[R] N} →
                                          (∀ {q : ℤ} {x : M},
                                              x ∈ ℳ q →
                                                ∀ (a : A),
                                                  dM (MulOpposite.op a • x) =
                                                    MulOpposite.op a • dM x + q.negOnePow • MulOpposite.op (d a) • x) →
                                            (∀ {q : ℤ} {x : N},
                                                x ∈ ℳN q →
                                                  ∀ (a : A),
                                                    dN (MulOpposite.op a • x) =
                                                      MulOpposite.op a • dN x +
                                                        q.negOnePow • MulOpposite.op (d a) • x) →
                                              (p : ℤ) → ↥(TauCeti.dgRightModuleCochains p) → M →ₗ[Aᵐᵒᵖ] N :=
fun {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
    [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [_root_.Module R N]
    [_root_.Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] {d : A →ₗ[R] A} {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    {dM : M →ₗ[R] M} {ℳN : ℤ → Submodule R N} {dN : N →ₗ[R] N}
    (hMl :
      ∀ {q : ℤ} {x : M},
        x ∈ ℳ q →
          ∀ (a : A), dM (MulOpposite.op a • x) = MulOpposite.op a • dM x + q.negOnePow • MulOpposite.op (d a) • x)
    (hNl :
      ∀ {q : ℤ} {x : N},
        x ∈ ℳN q →
          ∀ (a : A), dN (MulOpposite.op a • x) = MulOpposite.op a • dN x + q.negOnePow • MulOpposite.op (d a) • x)
    (p : ℤ) (f : ↥(TauCeti.dgRightModuleCochains p)) ↦
  { toFun := fun (x : M) ↦ dN (↑f x) - p.negOnePow • ↑f (dM x), map_add' := ⋯, map_smul' := ⋯ }
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains).

<a id="def-tauceti-dgrightmodulecochains-gradedcommutator"></a>
**`TauCeti.dgRightModuleCochains.gradedCommutator`** (line 158). The graded commutator `f ↦ dN ∘ f - (-1) ^ p • f ∘ dM` on degree-`p` right-module cochains.

```lean
def TauCeti.dgRightModuleCochains.gradedCommutator.{uR, uA, uM, uN} : {R : Type uR} →
  {A : Type uA} →
    {M : Type uM} →
      {N : Type uN} →
        [inst : CommRing R] →
          [inst_1 : Ring A] →
            [inst_2 : Algebra R A] →
              [inst_3 : AddCommGroup M] →
                [inst_4 : _root_.Module R M] →
                  [inst_5 : _root_.Module Aᵐᵒᵖ M] →
                    [inst_6 : IsScalarTower R Aᵐᵒᵖ M] →
                      [inst_7 : AddCommGroup N] →
                        [inst_8 : _root_.Module R N] →
                          [inst_9 : _root_.Module Aᵐᵒᵖ N] →
                            [inst_10 : IsScalarTower R Aᵐᵒᵖ N] →
                              {d : A →ₗ[R] A} →
                                {ℳ : ℤ → Submodule R M} →
                                  [DirectSum.Decomposition ℳ] →
                                    {dM : M →ₗ[R] M} →
                                      {ℳN : ℤ → Submodule R N} →
                                        {dN : N →ₗ[R] N} →
                                          TauCeti.LinearMap.IsHomogeneous dM ℳ ℳ 1 →
                                            (∀ {q : ℤ} {x : M},
                                                x ∈ ℳ q →
                                                  ∀ (a : A),
                                                    dM (MulOpposite.op a • x) =
                                                      MulOpposite.op a • dM x +
                                                        q.negOnePow • MulOpposite.op (d a) • x) →
                                              TauCeti.LinearMap.IsHomogeneous dN ℳN ℳN 1 →
                                                (∀ {q : ℤ} {x : N},
                                                    x ∈ ℳN q →
                                                      ∀ (a : A),
                                                        dN (MulOpposite.op a • x) =
                                                          MulOpposite.op a • dN x +
                                                            q.negOnePow • MulOpposite.op (d a) • x) →
                                                  (p : ℤ) →
                                                    ↥(TauCeti.dgRightModuleCochains p) →ₗ[R]
                                                      ↥(TauCeti.dgRightModuleCochains (p + 1)) :=
fun {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
    [_root_.Module R M] [_root_.Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [_root_.Module R N]
    [_root_.Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] {d : A →ₗ[R] A} {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    {dM : M →ₗ[R] M} {ℳN : ℤ → Submodule R N} {dN : N →ₗ[R] N} (hMh : TauCeti.LinearMap.IsHomogeneous dM ℳ ℳ 1)
    (hMl :
      ∀ {q : ℤ} {x : M},
        x ∈ ℳ q →
          ∀ (a : A), dM (MulOpposite.op a • x) = MulOpposite.op a • dM x + q.negOnePow • MulOpposite.op (d a) • x)
    (hNh : TauCeti.LinearMap.IsHomogeneous dN ℳN ℳN 1)
    (hNl :
      ∀ {q : ℤ} {x : N},
        x ∈ ℳN q →
          ∀ (a : A), dN (MulOpposite.op a • x) = MulOpposite.op a • dN x + q.negOnePow • MulOpposite.op (d a) • x)
    (p : ℤ) ↦
  {
    toFun := fun (f : ↥(TauCeti.dgRightModuleCochains p)) ↦
      ⟨TauCeti.dgRightModuleCochains.gradedCommutatorLinearMap✝ ⋯ ⋯ p f, ⋯⟩,
    map_add' := ⋯, map_smul' := ⋯ }
```

Uses: [`TauCeti.dgRightModuleCochains`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgrightmodulecochains), [`TauCeti.LinearMap.IsHomogeneous`](VERIFY-DEFINITIONS-4.md#def-tauceti-linearmap-ishomogeneous), [`_private.Library.ThirdParty.TauCeti.Algebra.Homology.DG.Module.Right.Hom.Complex.0.TauCeti.dgRightModuleCochains.gradedCommutatorLinearMap`](VERIFY-DEFINITIONS-3.md#def-private-library-thirdparty-tauceti-algebra-homology-dg-module-right-hom-complex-0-tauceti-dgrightmodulecochains-gradedcommutatorlinearmap).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Ginzburg/Basic.lean`

<a id="def-tauceti-ginzburghom"></a>
**`TauCeti.GinzburgHom`** (line 77). The arrows of the Ginzburg quiver of `Q`: the arrows of the doubled quiver `Quiver.Symmetrify Q`, together with one extra loop at every vertex.

```lean
inductive TauCeti.GinzburgHom.{u, v} : (Q : Type u) → [Quiver Q] → Q → Q → Type (max u v)
number of parameters: 3
constructors:
TauCeti.GinzburgHom.double : {Q : Type u} →
  [inst : Quiver Q] → {i j : Q} → (i ⟶ j) ⊕ (j ⟶ i) → TauCeti.GinzburgHom Q i j
TauCeti.GinzburgHom.loop : {Q : Type u} → [inst : Quiver Q] → (i : Q) → TauCeti.GinzburgHom Q i i
```

<a id="def-tauceti-ginzburgquiver"></a>
**`TauCeti.GinzburgQuiver`** (line 86). The Ginzburg quiver of `Q`: the doubled quiver with one extra loop adjoined at every vertex.

```lean
def TauCeti.GinzburgQuiver.{u} : Type u → Type u :=
fun (Q : Type u) ↦ Q
```

<a id="def-tauceti-instquiverginzburgquiver"></a>
**`TauCeti.instQuiverGinzburgQuiver`** (line 93). 

```lean
@[instance_reducible] def TauCeti.instQuiverGinzburgQuiver.{u, v} : {Q : Type u} →
  [Quiver Q] → Quiver (TauCeti.GinzburgQuiver Q) :=
fun {Q : Type u} [Quiver Q] ↦ { Hom := TauCeti.GinzburgHom Q }
```

Uses: [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver), [`TauCeti.GinzburgHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburghom).

<a id="def-tauceti-ginzburgof"></a>
**`TauCeti.ginzburgOf`** (line 98). The inclusion of the doubled quiver in the Ginzburg quiver, the identity on vertices.

```lean
def TauCeti.ginzburgOf.{u, v} : {Q : Type u} → [inst : Quiver Q] → Quiver.Symmetrify Q ⥤q TauCeti.GinzburgQuiver Q :=
fun {Q : Type u} [Quiver Q] ↦
  { obj := fun (v : Quiver.Symmetrify Q) ↦ v,
    map := fun {X Y : Quiver.Symmetrify Q} (a : X ⟶ Y) ↦ TauCeti.GinzburgHom.double a }
```

Uses: [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.GinzburgHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburghom), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

<a id="def-tauceti-ginzburgmap"></a>
**`TauCeti.ginzburgMap`** (line 166). The homomorphism from the doubled path algebra to the Ginzburg path algebra induced by `TauCeti.ginzburgOf`.

```lean
def TauCeti.ginzburgMap.{u, v, w} : {Q : Type u} →
  [inst : Quiver Q] →
    (k : Type w) →
      [inst_1 : CommSemiring k] →
        [inst_2 : Finite Q] →
          TauCeti.pathAlgebra k (Quiver.Symmetrify Q) →ₐ[k] TauCeti.pathAlgebra k (TauCeti.GinzburgQuiver Q) :=
fun {Q : Type u} [Quiver Q] (k : Type w) [CommSemiring k] [Finite Q] ↦
  TauCeti.PathAlgebra.mapAlgHom k TauCeti.ginzburgOf ⋯
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.PathAlgebra.mapAlgHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-mapalghom), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver), [`TauCeti.ginzburgOf`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgof).

<a id="def-tauceti-ginzburgoriginalmap"></a>
**`TauCeti.ginzburgOriginalMap`** (line 192). The inclusion of the path algebra of `Q` in the path algebra of the Ginzburg quiver, sending every arrow of `Q` to the corresponding original arrow.

```lean
def TauCeti.ginzburgOriginalMap.{u, v, w} : {Q : Type u} →
  [inst : Quiver Q] →
    (k : Type w) →
      [inst_1 : CommSemiring k] →
        [inst_2 : Finite Q] → TauCeti.pathAlgebra k Q →ₐ[k] TauCeti.pathAlgebra k (TauCeti.GinzburgQuiver Q) :=
fun {Q : Type u} [Quiver Q] (k : Type w) [CommSemiring k] [Finite Q] ↦
  (TauCeti.ginzburgMap k).comp (TauCeti.PathAlgebra.mapAlgHom k Quiver.Symmetrify.of ⋯)
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.ginzburgMap`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgmap), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.PathAlgebra.mapAlgHom`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-mapalghom), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/Ginzburg/ThreeDimensional.lean`

<a id="def-tauceti-ginzburgthreedegree"></a>
**`TauCeti.ginzburgThreeDegree`** (line 87). The cohomological degree of an arrow of the Ginzburg quiver in the three-dimensional Ginzburg algebra: the original arrows of `Q` sit in degree `0`, their formal reverses in degree `-1`, and the adjoined loops in degree `-2`.

```lean
def TauCeti.ginzburgThreeDegree.{u, v} : {Q : Type u} →
  [inst : Quiver Q] → {i j : TauCeti.GinzburgQuiver Q} → (i ⟶ j) → ℤ :=
fun {Q : Type u} [Quiver Q] (x x_1 : TauCeti.GinzburgQuiver Q) (x_2 : x ⟶ x_1) ↦
  match x, x_1, x_2 with
  | i, a, TauCeti.GinzburgHom.double (Sum.inl val) => 0
  | i, a, TauCeti.GinzburgHom.double (Sum.inr val) => -1
  | x, .(x), TauCeti.GinzburgHom.loop .(x) => -2
```

Uses: [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

<a id="def-tauceti-ginzburgthreearrowrelator"></a>
**`TauCeti.ginzburgThreeArrowRelator`** (line 178). The relator assigned to an arrow in the three-dimensional Ginzburg differential of `(Q, W)`: zero on the original arrows, the cyclic derivative `∂_a W` on the reverse `a*` of an arrow `a`, and the local preprojective relator at the vertex of an adjoined loop.

```lean
def TauCeti.ginzburgThreeArrowRelator.{u, v, w} : {Q : Type u} →
  [inst : Quiver Q] →
    (k : Type w) →
      [inst_1 : CommRing k] →
        [Fintype Q] →
          [(i j : Q) → Fintype (i ⟶ j)] →
            TauCeti.pathAlgebra k Q →
              {i j : TauCeti.GinzburgQuiver Q} → (i ⟶ j) → TauCeti.pathAlgebra k (TauCeti.GinzburgQuiver Q) :=
fun {Q : Type u} [Quiver Q] (k : Type w) [CommRing k] [Fintype Q] [(i j : Q) → Fintype (i ⟶ j)]
    (W : TauCeti.pathAlgebra k Q) (x x_1 : TauCeti.GinzburgQuiver Q) (x_2 : x ⟶ x_1) ↦
  match x, x_1, x_2 with
  | i, a, TauCeti.GinzburgHom.double (Sum.inl val) => 0
  | i, a, TauCeti.GinzburgHom.double (Sum.inr a_1) =>
    (TauCeti.ginzburgOriginalMap k) ((TauCeti.PathAlgebra.cyclicDerivative k a_1) W)
  | i, .(i), TauCeti.GinzburgHom.loop i => (TauCeti.ginzburgMap k) (TauCeti.localPreprojectiveRelator k i)
```

Uses: [`TauCeti.PathAlgebra.instSemiringPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instsemiringpathalgebra), [`TauCeti.ginzburgOriginalMap`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgoriginalmap), [`TauCeti.ginzburgMap`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgmap), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.PathAlgebra.instAlgebraPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instalgebrapathalgebra), [`TauCeti.localPreprojectiveRelator`](VERIFY-DEFINITIONS-4.md#def-tauceti-localpreprojectiverelator), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra), [`TauCeti.PathAlgebra.cyclicDerivative`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-cyclicderivative), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

<a id="def-tauceti-ginzburgthreedifferential"></a>
**`TauCeti.ginzburgThreeDifferential`** (line 230). The three-dimensional Ginzburg differential of `(Q, W)`: the degree `+1` graded derivation which kills the original arrows, sends the reverse `a*` of an arrow `a` to the cyclic derivative `∂_a W`, and sends the loop `t_i` to the local preprojective relator `ρ_i`.

```lean
def TauCeti.ginzburgThreeDifferential.{u, v, w} : {Q : Type u} →
  [inst : Quiver Q] →
    (k : Type w) →
      [inst_1 : CommRing k] →
        [Fintype Q] →
          [(i j : Q) → Fintype (i ⟶ j)] →
            TauCeti.pathAlgebra k Q →
              TauCeti.pathAlgebra k (TauCeti.GinzburgQuiver Q) →ₗ[k] TauCeti.pathAlgebra k (TauCeti.GinzburgQuiver Q) :=
fun {Q : Type u} [Quiver Q] (k : Type w) [CommRing k] [Fintype Q] [(i j : Q) → Fintype (i ⟶ j)]
    (W : TauCeti.pathAlgebra k Q) ↦
  TauCeti.PathAlgebra.liftDerivation k (fun {a b : TauCeti.GinzburgQuiver Q} ↦ TauCeti.ginzburgThreeDegree)
    fun {a b : TauCeti.GinzburgQuiver Q} ↦ TauCeti.ginzburgThreeArrowRelator k W
```

Uses: [`TauCeti.ginzburgThreeArrowRelator`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreearrowrelator), [`TauCeti.PathAlgebra.instModulePathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instmodulepathalgebra), [`TauCeti.instQuiverGinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-instquiverginzburgquiver), [`TauCeti.PathAlgebra.liftDerivation`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-liftderivation), [`TauCeti.pathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra), [`TauCeti.ginzburgThreeDegree`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgthreedegree), [`TauCeti.PathAlgebra.instAddCommMonoidPathAlgebra`](VERIFY-DEFINITIONS-4.md#def-tauceti-pathalgebra-instaddcommmonoidpathalgebra), [`TauCeti.GinzburgQuiver`](VERIFY-DEFINITIONS-3.md#def-tauceti-ginzburgquiver).

## File `Library/ThirdParty/TauCeti/Algebra/Homology/SquareZero.lean`

<a id="def-linearmap-mappingcone"></a>
**`LinearMap.mappingCone`** (line 315). The mapping cone of a linear map `f : M → N` between modules with endomorphisms `d` and `e`: the endomorphism `(m, n) ↦ (-d m, f m + e n)` of `M × N`.

```lean
def LinearMap.mappingCone.{u_1, u_2, u_3} : {S : Type u_1} →
  {M : Type u_2} →
    {N : Type u_3} →
      [inst : Semiring S] →
        [inst_1 : AddCommGroup M] →
          [inst_2 : _root_.Module S M] →
            [inst_3 : AddCommMonoid N] →
              [inst_4 : _root_.Module S N] → (M →ₗ[S] M) → (N →ₗ[S] N) → (M →ₗ[S] N) → M × N →ₗ[S] M × N :=
fun {S : Type u_1} {M : Type u_2} {N : Type u_3} [Semiring S] [AddCommGroup M] [_root_.Module S M] [AddCommMonoid N]
    [_root_.Module S N] (d : M →ₗ[S] M) (e : N →ₗ[S] N) (f : M →ₗ[S] N) ↦
  ((-d) ∘ₗ LinearMap.fst S M N).prod (f.coprod e)
```

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Internal.lean`

<a id="def-tauceti-internalgrading"></a>
**`TauCeti.InternalGrading`** (line 88). An internal grading of an `R`-module `M` indexed by `ι`, with integer degrees by default.

```lean
structure TauCeti.InternalGrading.{u, v} (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [_root_.Module R M]
  (ι : Type := ℤ) [DecidableEq ι] : Type v
number of parameters: 7
fields:
  TauCeti.InternalGrading.piece : ι → Submodule R M
  TauCeti.InternalGrading.isInternal : DirectSum.IsInternal self.piece
constructor:
  TauCeti.InternalGrading.mk.{u, v} {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M]
    {ι : optParam Type ℤ} [DecidableEq ι] (piece : ι → Submodule R M) (isInternal : DirectSum.IsInternal piece) :
    TauCeti.InternalGrading R M ι
```

<a id="def-tauceti-internalgrading-instdecompositionsubmodulepiece"></a>
**`TauCeti.InternalGrading.instDecompositionSubmodulePiece`** (line 114). The decomposition attached to an internal grading.

```lean
@[instance_reducible] def TauCeti.InternalGrading.instDecompositionSubmodulePiece.{u, v} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] →
          {ι : Type} →
            [inst_3 : DecidableEq ι] → (G : TauCeti.InternalGrading R M ι) → DirectSum.Decomposition G.piece :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] {ι : Type} [DecidableEq ι]
    (G : TauCeti.InternalGrading R M ι) ↦
  DirectSum.IsInternal.chooseDecomposition G.piece ⋯
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-tauceti-internalgrading-ofdecomposition"></a>
**`TauCeti.InternalGrading.ofDecomposition`** (line 118). The internal grading carried by a family of submodules with a `DirectSum.Decomposition`.

```lean
def TauCeti.InternalGrading.ofDecomposition.{u, v} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] →
          {ι : Type} →
            [inst_3 : DecidableEq ι] →
              (ℳ : ι → Submodule R M) → [DirectSum.Decomposition ℳ] → TauCeti.InternalGrading R M ι :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] {ι : Type} [DecidableEq ι]
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] ↦
  { piece := ℳ, isInternal := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-tauceti-internalgrading-map"></a>
**`TauCeti.InternalGrading.map`** (line 208). Transport an internal grading across a linear equivalence.

```lean
def TauCeti.InternalGrading.map.{u, v, w} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] →
          {ι : Type} →
            [inst_3 : DecidableEq ι] →
              {N : Type w} →
                [inst_4 : AddCommMonoid N] →
                  [inst_5 : _root_.Module R N] →
                    TauCeti.InternalGrading R M ι → (M ≃ₗ[R] N) → TauCeti.InternalGrading R N ι :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] {ι : Type} [DecidableEq ι] {N : Type w}
    [AddCommMonoid N] [_root_.Module R N] (G : TauCeti.InternalGrading R M ι) (e : M ≃ₗ[R] N) ↦
  { piece := fun (p : ι) ↦ Submodule.map (↑e) (G.piece p), isInternal := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Opposite.lean`

<a id="def-tauceti-internalgrading-opposite"></a>
**`TauCeti.InternalGrading.opposite`** (line 67). The internal grading on the multiplicative opposite, with `op x` in the same degree as `x`.

```lean
def TauCeti.InternalGrading.opposite.{u, v} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] → TauCeti.InternalGrading R M ℤ → TauCeti.InternalGrading R Mᵐᵒᵖ ℤ :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] (G : TauCeti.InternalGrading R M ℤ) ↦
  G.map (MulOpposite.opLinearEquiv R)
```

Uses: [`TauCeti.InternalGrading.map`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-map), [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Prod.lean`

<a id="def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinl"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInl`** (line 36). 

```lean
private def TauCeti.InternalGrading.prodInl.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                (G : TauCeti.InternalGrading R M ℤ) →
                  (H : TauCeti.InternalGrading R N ℤ) →
                    (p : ℤ) → ↥(G.piece ℤ p) →ₗ[R] ↥((G.piece ℤ p).prod (H.piece ℤ p)) :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) (p : ℤ) ↦
  LinearMap.codRestrict ((G.piece ℤ p).prod (H.piece ℤ p)) (LinearMap.inl R M N ∘ₗ (G.piece ℤ p).subtype) ⋯
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinr"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInr`** (line 40). 

```lean
private def TauCeti.InternalGrading.prodInr.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                (G : TauCeti.InternalGrading R M ℤ) →
                  (H : TauCeti.InternalGrading R N ℤ) →
                    (p : ℤ) → ↥(H.piece ℤ p) →ₗ[R] ↥((G.piece ℤ p).prod (H.piece ℤ p)) :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) (p : ℤ) ↦
  LinearMap.codRestrict ((G.piece ℤ p).prod (H.piece ℤ p)) (LinearMap.inr R M N ∘ₗ (H.piece ℤ p).subtype) ⋯
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

<a id="def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-proddecompose"></a>
**`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodDecompose`** (line 44). 

```lean
private def TauCeti.InternalGrading.prodDecompose.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                (G : TauCeti.InternalGrading R M ℤ) →
                  (H : TauCeti.InternalGrading R N ℤ) →
                    M × N →ₗ[R] DirectSum ℤ fun (p : ℤ) ↦ ↥((G.piece ℤ p).prod (H.piece ℤ p)) :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) ↦
  DirectSum.lmap (TauCeti.InternalGrading.prodInl✝ G H) ∘ₗ
      ↑(DirectSum.decomposeLinearEquiv (G.piece ℤ)) ∘ₗ LinearMap.fst R M N +
    DirectSum.lmap (TauCeti.InternalGrading.prodInr✝ G H) ∘ₗ
      ↑(DirectSum.decomposeLinearEquiv (H.piece ℤ)) ∘ₗ LinearMap.snd R M N
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.instDecompositionSubmodulePiece`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-instdecompositionsubmodulepiece), [`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInr`](VERIFY-DEFINITIONS-3.md#def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinr), [`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodInl`](VERIFY-DEFINITIONS-3.md#def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-prodinl).

<a id="def-tauceti-internalgrading-prod"></a>
**`TauCeti.InternalGrading.prod`** (line 91). The componentwise internal grading on a product of modules.

```lean
def TauCeti.InternalGrading.prod.{u, v, w} : {R : Type u} →
  [inst : Semiring R] →
    {M : Type v} →
      {N : Type w} →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : _root_.Module R M] →
              [inst_4 : _root_.Module R N] →
                TauCeti.InternalGrading R M ℤ → TauCeti.InternalGrading R N ℤ → TauCeti.InternalGrading R (M × N) ℤ :=
fun {R : Type u} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M] [AddCommMonoid N] [_root_.Module R M]
    [_root_.Module R N] (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ) ↦
  TauCeti.InternalGrading.ofDecomposition fun (p : ℤ) ↦ (G.piece ℤ p).prod (H.piece ℤ p)
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading), [`TauCeti.InternalGrading.ofDecomposition`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading-ofdecomposition), [`_private.Library.ThirdParty.TauCeti.Algebra.Module.GradedModule.Prod.0.TauCeti.InternalGrading.prodDecompose`](VERIFY-DEFINITIONS-3.md#def-private-library-thirdparty-tauceti-algebra-module-gradedmodule-prod-0-tauceti-internalgrading-proddecompose).

## File `Library/ThirdParty/TauCeti/Algebra/Module/GradedModule/Shift.lean`

<a id="def-tauceti-internalgrading-shift"></a>
**`TauCeti.InternalGrading.shift`** (line 69). The shift of an internal grading by `c`: its degree-`p` piece is the degree-`(p + c)` piece of the original grading.

```lean
def TauCeti.InternalGrading.shift.{u, v} : {R : Type u} →
  {M : Type v} →
    [inst : Semiring R] →
      [inst_1 : AddCommMonoid M] →
        [inst_2 : _root_.Module R M] → TauCeti.InternalGrading R M ℤ → ℤ → TauCeti.InternalGrading R M ℤ :=
fun {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [_root_.Module R M] (G : TauCeti.InternalGrading R M ℤ)
    (c : ℤ) ↦
  { piece := fun (p : ℤ) ↦ G.piece ℤ (p + c), isInternal := ⋯ }
```

Uses: [`TauCeti.InternalGrading`](VERIFY-DEFINITIONS-3.md#def-tauceti-internalgrading).

## File `Library/ThirdParty/TauCeti/Algebra/Ring/NegOnePow.lean`

<a id="def-tauceti-negonepowcast"></a>
**`TauCeti.negOnePowCast`** (line 49). The scalar `(-1) ^ e` in a ground ring.

```lean
def TauCeti.negOnePowCast.{uR} : (R : Type uR) → [Ring R] → ℤ → R :=
fun (R : Type uR) [Ring R] (e : ℤ) ↦ ↑↑e.negOnePow
```

## File `Library/ThirdParty/TauCeti/CategoryTheory/DG/Basic.lean`

<a id="def-tauceti-dgcategory"></a>
**`TauCeti.DGCategory`** (line 77). A differential graded category over a commutative ring `R`: a category enriched in cochain complexes of `R`-modules.

```lean
@[reducible] def TauCeti.DGCategory.{v, u} : (R : Type v) → [CommRing R] → Type u → Type (max (max u (v + 1)) v) :=
fun (R : Type v) [CommRing R] (C : Type u) ↦ CategoryTheory.EnrichedCategory (CochainComplex (ModuleCat R) ℤ) C
```

<a id="def-tauceti-dghomcomplex"></a>
**`TauCeti.dgHomComplex`** (line 86). The Hom complex of a differential graded category.

```lean
@[reducible] def TauCeti.dgHomComplex.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [TauCeti.DGCategory R C] → C → C → CochainComplex (ModuleCat R) ℤ :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (X Y : C) ↦ X ⟶[CochainComplex (ModuleCat R) ℤ] Y
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgcategory).

<a id="def-tauceti-dghom"></a>
**`TauCeti.DGHom`** (line 90). The `R`-module of morphisms `X ⟶ Y` of degree `n` in a differential graded category.

```lean
@[reducible] def TauCeti.DGHom.{v, u} : (R : Type v) →
  [inst : CommRing R] → {C : Type u} → [TauCeti.DGCategory R C] → ℤ → C → C → Type v :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] (n : ℤ) (X Y : C) ↦
  ↑((TauCeti.dgHomComplex R X Y).X n)
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgcategory), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghomcomplex).

<a id="def-tauceti-dgdifferential"></a>
**`TauCeti.dgDifferential`** (line 93). The differential of a differential graded category, raising the degree of a morphism by one.

```lean
@[reducible] def TauCeti.dgDifferential.{v, u} : (R : Type v) →
  [inst : CommRing R] →
    {C : Type u} →
      [inst_1 : TauCeti.DGCategory R C] →
        {X Y : C} → (n : ℤ) → TauCeti.DGHom R n X Y →ₗ[R] TauCeti.DGHom R (n + 1) X Y :=
fun (R : Type v) [CommRing R] {C : Type u} [TauCeti.DGCategory R C] {X Y : C} (n : ℤ) ↦
  ModuleCat.Hom.hom ((TauCeti.dgHomComplex R X Y).d n (n + 1))
```

Uses: [`TauCeti.DGCategory`](VERIFY-DEFINITIONS-3.md#def-tauceti-dgcategory), [`TauCeti.DGHom`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghom), [`TauCeti.dgHomComplex`](VERIFY-DEFINITIONS-3.md#def-tauceti-dghomcomplex).
