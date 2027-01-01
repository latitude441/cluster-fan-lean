/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base001.Basic
public import Library.Steps.Brg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L85NonsplitCore

abbrev Pt := Fin 4

/-- A choice in the four-point model: `h` on two-sets, four fixed-point-free maps. -/
structure Choice where
  h : Finset Pt → Finset Pt
  fP : Pt → Pt
  gP : Pt → Pt
  fQ : Pt → Pt
  gQ : Pt → Pt

/-- The constraint on `h`: a two-set goes to a two-set that meets it in exactly one point. -/
def ValidH (h : Finset Pt → Finset Pt) : Prop :=
  ∀ B : Finset Pt, B.card = 2 → (h B).card = 2 ∧ (h B ∩ B).card = 1

/-- The constraints that the stabiliser descriptions put on a choice. -/
def Choice.Valid (c : Choice) : Prop :=
  ValidH c.h ∧
  (∀ x, c.fP x ≠ x) ∧ (∀ x, c.gP x ≠ x) ∧ (∀ x, c.fQ x ≠ x) ∧ (∀ x, c.gQ x ≠ x)

inductive Atom
  | A (i : Pt)
  | C (i : Pt)
  | I (Z : Finset Pt)
  | P (i j : Pt)
  | Q (i j : Pt)
  deriving DecidableEq, Fintype

/-- Presence of an atom in the orbit complex of the element `w`. -/
def Present (c : Choice) (w : Equiv.Perm Pt) : Atom → Prop
  | .A i => w i = i
  | .C i => w i = i
  | .I Z => Z.card = 2 ∧ c.h (Z.map w.toEmbedding) = Z
  | .P i j => i ≠ j ∧ c.fP (w i) = j ∧ c.gP (w j) = i
  | .Q i j => i ≠ j ∧ c.fQ (w i) = j ∧ c.gQ (w j) = i

/-- One direction of adjacency (the graph uses its symmetric closure). -/
def Adj1 : Atom → Atom → Prop
  | .A i, .C j => i ≠ j
  | .P i j, .C l => l ≠ i ∧ l ≠ j
  | .Q i j, .A l => l ≠ i ∧ l ≠ j
  | .P i j, .I Z => i ∈ Z ∧ j ∉ Z
  | .Q i j, .I Z => i ∈ Z ∧ j ∉ Z
  | _, _ => False

/-- The orbit complex of `w` in the four-point model (a graph). -/
def G (c : Choice) (w : Equiv.Perm Pt) : SimpleGraph {a : Atom // Present c w a} where
  Adj x y := Adj1 x.1 y.1 ∨ Adj1 y.1 x.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases x with ⟨a, _⟩
    cases a <;> simp [Adj1] at h⟩

/-- `a, b, z, d` are the four points in some order. -/
def Distinct4 (a b z d : Pt) : Prop := a ≠ b ∧ a ≠ z ∧ a ≠ d ∧ b ≠ z ∧ b ≠ d ∧ z ≠ d

instance (a b z d : Pt) : Decidable (Distinct4 a b z d) := by unfold Distinct4; infer_instance

/-- Test `X_T` in the row `(a, b, z, d)`. -/
def XT (f g : Pt → Pt) (a b d : Pt) : Prop := f b = d ∧ g d = a
/-- Test `Y_T` in the row `(a, b, z, d)`. -/
def YT (f g : Pt → Pt) (a b z : Pt) : Prop := f z = b ∧ g a = z

/-- `Y_P` or `X_Q`. -/
def K1 (fP gP fQ gQ : Pt → Pt) (a b z d : Pt) : Prop := YT fP gP a b z ∨ XT fQ gQ a b d
/-- `X_P` or `Y_Q`. -/
def K2 (fP gP fQ gQ : Pt → Pt) (a b z d : Pt) : Prop := XT fP gP a b d ∨ YT fQ gQ a b z

/-- `h` is admissible: every transposition has a present `I` atom. -/
def Admissible (h : Finset Pt → Finset Pt) : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ Z : Finset Pt, Z.card = 2 ∧ h (Z.map (Equiv.swap a b).toEmbedding) = Z

/-- The finite core:
The rows of `h` are the `(a, b, z, d)` with `h {b, z} = {a, z}`, one for each two-set `{b, z}`. -/
def CoreFinite : Prop :=
  ∀ h : Finset Pt → Finset Pt, ValidH h → Admissible h → ∀ fP gP fQ gQ : Pt → Pt,
    ¬ ∀ a b z d : Pt, Distinct4 a b z d → h {b, z} = {a, z} →
      K1 fP gP fQ gQ a b z d ∧ K2 fP gP fQ gQ a b z d

/-- The graph as a simplicial complex: the empty face, the vertices and the edges. -/
noncomputable def graphComplex {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun s => s.card ≤ 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H.Adj x y

noncomputable instance (c : Choice) (w : Equiv.Perm Pt) : Fintype {a : Atom // Present c w a} :=
  Fintype.ofFinite _

/-! ### The statements -/

/-- Step 3: a graph is Cohen-Macaulay over `ℤ` if and only if it has no edge or it is connected. -/
def Step3Statement : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (H : SimpleGraph V),
    F1.IsCM (graphComplex H) ↔ (∀ x y, ¬ H.Adj x y) ∨ H.Connected

/-- Step 4: the graph of a transposition `(a b)` with fixed points `p, q` has the two base edges `A_p - C_q` and
`A_q - C_p`; the present `A` and `C` atoms are exactly those with index `p` or `q`; if the graph is connected, then
an `I` atom is present. -/
def Step4Statement : Prop :=
  ∀ c : Choice, c.Valid → ∀ a b p q : Pt, Distinct4 a b p q →
    (∃ x y x' y' : {v : Atom // Present c (Equiv.swap a b) v},
      x.1 = .A p ∧ y.1 = .C q ∧ x'.1 = .A q ∧ y'.1 = .C p ∧
      (G c (Equiv.swap a b)).Adj x y ∧ (G c (Equiv.swap a b)).Adj x' y') ∧
    (∀ i, (Present c (Equiv.swap a b) (.A i) ↔ i = p ∨ i = q) ∧
      (Present c (Equiv.swap a b) (.C i) ↔ i = p ∨ i = q)) ∧
    ((G c (Equiv.swap a b)).Connected → ∃ Z : Finset Pt, Present c (Equiv.swap a b) (.I Z))

/-- Step 5: if every transposition has an `I` atom, then every transposition has exactly one, and every two-set
gives a row: it is `{b, z}` with `h {b, z} = {a, z}`, and `I_{a,z}` is present for `(a b)`. -/
def Step5Statement : Prop :=
  ∀ c : Choice, c.Valid → Admissible c.h →
    (∀ a b : Pt, a ≠ b → ∃! Z : Finset Pt, Present c (Equiv.swap a b) (.I Z)) ∧
    (∀ B : Finset Pt, B.card = 2 → ∃ a b z d : Pt, Distinct4 a b z d ∧ B = {b, z} ∧ c.h B = {a, z} ∧
      Present c (Equiv.swap a b) (.I {a, z}))

/-- Step 6 (only if): -/
def Step6Statement : Prop :=
  ∀ c : Choice, c.Valid → ∀ a b z d : Pt, Distinct4 a b z d →
    (∀ Z : Finset Pt, Present c (Equiv.swap a b) (.I Z) → Z = {a, z}) →
    (G c (Equiv.swap a b)).Connected →
      K1 c.fP c.gP c.fQ c.gQ a b z d ∧ K2 c.fP c.gP c.fQ c.gQ a b z d

/-- for every valid choice some transposition gives a disconnected graph. -/
def CoreStatement : Prop :=
  ∀ c : Choice, c.Valid → ∃ i j : Pt, i ≠ j ∧ ¬ (G c (Equiv.swap i j)).Connected

/-- The core for complexes: -/
def CoreCMStatement : Prop :=
  ∀ [LinearOrder Atom], ∀ c : Choice, c.Valid →
    ∃ i j : Pt, i ≠ j ∧ ¬ F1.IsCM (graphComplex (G c (Equiv.swap i j)))

/-- the bridge. The bridge says: every `ρ` has a valid choice `c` of the
four-point model such that, for each transposition `t`, if `K ρ t` is Cohen-Macaulay over `ℤ`, then the graph
`G c t` is Cohen-Macaulay over `ℤ`. -/
def BridgeOpen [LinearOrder Atom] {R U : Type*} [LinearOrder U] (K : R → Equiv.Perm Pt → Finset (Finset U)) : Prop :=
  ∀ ρ : R, ∃ c : Choice, c.Valid ∧ ∀ i j : Pt, i ≠ j →
    F1.IsCM (K ρ (Equiv.swap i j)) → F1.IsCM (graphComplex (G c (Equiv.swap i j)))

/-- What the bridge gives: with it, every `u`-choice fails at some transposition. -/
def FromBridgeStatement : Prop :=
  ∀ [LinearOrder Atom], ∀ (R U : Type) [LinearOrder U] (K : R → Equiv.Perm Pt → Finset (Finset U)),
    BridgeOpen K → ∀ ρ : R, ∃ i j : Pt, i ≠ j ∧ ¬ F1.IsCM (K ρ (Equiv.swap i j))

end L85NonsplitCore

namespace L85Bridge

open F1 F16 L85NonsplitCore

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- at every vertex `v = (a, y)` of `CPF(W)` an element `ρ v` of `W` with `ρ(v) x_a = y`. (Off the vertices
the value is free and is not used.) -/
def IsUChoice [Finite W] (χ : Bicolouring cs) (ρ : CPFVtx B → W) : Prop :=
  ∀ v : CPFVtx B, {v} ∈ cpf cs χ → CoxeterSystem.geometricRepresentation cs (ρ v) (xv χ v.root) = v.pt

/-- The product's own lift `R_ρ(a, y) = (R a, u t_a^μ(a) x_(R a))`, `u = ρ(a, y)`: `kappa χ a` is the product of `t_a` over the levels `0 ≤ i < H` that hold
`a`, and `H = χ.order` is the order of `c = c_b c_w` of the whole (product) system. -/
noncomputable def Rrho (χ : Bicolouring cs) (ρ : CPFVtx B → W) (v : CPFVtx B) : CPFVtx B :=
  ⟨Rphi χ v.root, CoxeterSystem.geometricRepresentation cs (ρ v * kappa χ v.root) (xv χ (Rphi χ v.root))⟩

/-- `K_ρ(w)`: -/
noncomputable def Krho [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ρ : CPFVtx B → W) (w : W) :
    Finset (Finset (AtomOf (CPFVtx B))) :=
  orbitC (cpf cs χ) (fun v => Sx χ (Rrho χ ρ (act cs w v)))

/-- bonds 3 along the path, 2 for the end nodes, and no
edge from the three nodes to another node. -/
structure IsA3Component (M : CoxeterMatrix B) (ν : Fin 3 → B) : Prop where
  path : ∀ i j : Fin 3, M (ν i) (ν j) = if i = j then 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 3 else 2
  off : ∀ b, b ∉ Set.range ν → ∀ j, M b (ν j) = 2

/-- the centred basis vectors `e_0, ..., e_3` with `e_k - e_(k+1) = α_(ν k)`. -/
noncomputable def pointV (ν : Fin 3 → B) : Fin 4 → (B →₀ ℝ) :=
  let e : B →₀ ℝ := (3/4 : ℝ) • simpleRoot (ν 0) + (1/2 : ℝ) • simpleRoot (ν 1) + (1/4 : ℝ) • simpleRoot (ν 2)
  ![e, e - simpleRoot (ν 0), e - simpleRoot (ν 0) - simpleRoot (ν 1),
    e - simpleRoot (ν 0) - simpleRoot (ν 1) - simpleRoot (ν 2)]

end Defs

def A2A3 : CoxeterMatrix (Fin 2 ⊕ Fin 3) where
  M := Matrix.of fun x y => match x, y with
    | .inl i, .inl j => if i = j then 1 else 3
    | .inr i, .inr j => if i = j then 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 3 else 2
    | _, _ => 2
  isSymm := Matrix.IsSymm.ext (by rintro (i | i) (j | j) <;> revert i j <;> decide)
  diagonal := by rintro (i | i) <;> revert i <;> decide
  off_diagonal := by rintro (i | i) (j | j) <;> revert i j <;> decide

def A3only : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j => if i = j then 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 3 else 2
  isSymm := Matrix.IsSymm.ext (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  diagonal := by intro i; fin_cases i <;> decide
  off_diagonal := by intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide

def BridgeStatement : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem A2A3 W) (χ : Bicolouring cs),
    χ.colour (.inr 0) = true → χ.colour (.inr 1) = false → χ.colour (.inr 2) = true →
      ∃ lift : Equiv.Perm Pt → W,
        (∀ t, lift t ∈ Subgroup.closure (Set.range fun i : Fin 3 => cs.simple (.inr i))) ∧
        (∀ t i, CoxeterSystem.geometricRepresentation cs (lift t) (pointV Sum.inr i) = pointV Sum.inr (t i)) ∧
        ∀ [LinearOrder Atom],
          BridgeOpen (fun (ρ : {ρ : CPFVtx (Fin 2 ⊕ Fin 3) → W // IsUChoice χ ρ}) (t : Equiv.Perm Pt) =>
            Krho cs χ ρ.1 (lift t))

def NonsplitA2A3 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem A2A3 W) (χ : Bicolouring cs),
    χ.colour (.inr 0) = true → χ.colour (.inr 1) = false → χ.colour (.inr 2) = true →
      χ.order = 12 ∧
      ∀ ρ : CPFVtx (Fin 2 ⊕ Fin 3) → W, IsUChoice χ ρ →
        ∃ w ∈ Subgroup.closure (Set.range fun i : Fin 3 => cs.simple (.inr i)), cs.IsReflection w ∧
          ¬ F1.IsCM (Krho cs χ ρ w)

def NonsplitComponent : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ν : Fin 3 → B), IsA3Component M ν →
      χ.colour (ν 0) = true → χ.colour (ν 1) = false → χ.colour (ν 2) = true → 3 ∣ χ.order →
      ∀ ρ : CPFVtx B → W, IsUChoice χ ρ →
        ∃ w ∈ Subgroup.closure (Set.range fun i => cs.simple (ν i)), cs.IsReflection w ∧ ¬ F1.IsCM (Krho cs χ ρ w)

/-- some `K(SR, w)` is not Cohen-Macaulay. -/
def RecordSRFails : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem A2A3 W) (χ : Bicolouring cs),
    χ.colour (.inr 0) = true → χ.colour (.inr 1) = false → χ.colour (.inr 2) = true →
      ∃ w : W, cs.IsReflection w ∧ ¬ F1.IsCM (Kfw cs χ Refl.SR w)

/-- `S` does not depend on the choice: at each vertex the library's `S` (one fixed choice of `u`) is `(S a, u t_a^e c_w x_(S a))`
for the `u` of every `u`-choice (`lam χ a = t_a^e c_w`). So `K_ρ(w)` is the orbit complex of `S ∘ R_ρ ∘ w` with `S` in the same choice. -/
def SFree : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ρ : CPFVtx B → W), IsUChoice χ ρ → ∀ v : CPFVtx B, {v} ∈ cpf cs χ →
      Sx χ v = ⟨Sphi χ v.root, CoxeterSystem.geometricRepresentation cs (ρ v * lam χ v.root) (xv χ (Sphi χ v.root))⟩

/-- The statements are not empty: -/
def NotEmpty : Prop :=
  (∀ (W : Type) [Group W], CoxeterSystem A2A3 W → Finite W) ∧
  ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem A2A3 W) (χ : Bicolouring cs),
    χ.colour (.inr 0) = true ∧ χ.colour (.inr 1) = false ∧ χ.colour (.inr 2) = true ∧ ∃ ρ, IsUChoice χ ρ

def PlantThree : Prop :=
  ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem A3only W) (χ : Bicolouring cs),
    IsA3Component A3only id ∧ χ.colour 0 = true ∧ χ.colour 1 = false ∧ χ.colour 2 = true ∧ ¬ 3 ∣ χ.order ∧
      ∃ ρ, IsUChoice χ ρ ∧ ∀ w, F1.IsCM (Krho cs χ ρ w)

end L85Bridge

namespace L85NonsplitCore

instance (h : Finset Pt → Finset Pt) : Decidable (ValidH h) := by unfold ValidH; infer_instance
instance (h : Finset Pt → Finset Pt) : Decidable (Admissible h) := by unfold Admissible; infer_instance
instance (f g : Pt → Pt) (a b d : Pt) : Decidable (XT f g a b d) := by unfold XT; infer_instance
instance (f g : Pt → Pt) (a b z : Pt) : Decidable (YT f g a b z) := by unfold YT; infer_instance
instance (fP gP fQ gQ : Pt → Pt) (a b z d : Pt) : Decidable (K1 fP gP fQ gQ a b z d) := by
  unfold K1; infer_instance
instance (fP gP fQ gQ : Pt → Pt) (a b z d : Pt) : Decidable (K2 fP gP fQ gQ a b z d) := by
  unfold K2; infer_instance

/-- The core is a decidable statement (all quantifiers are over finite types). -/
instance : Decidable CoreFinite := by unfold CoreFinite; infer_instance

/-! ### A conflict search and its soundness -/

/-- The equations: `f_T x = y`, `g_T x = y` (`true` is the family P), and "the two-set number `k` belongs to
the transposition `(a b)`". -/
inductive Eqn
  | f (T : Bool) (x y : Pt)
  | g (T : Bool) (x y : Pt)
  | t (a b : Pt) (k : Fin 6)

/-- Two equations that give two values to one function at one point. -/
def conflict : Eqn → Eqn → Bool
  | .f T x y, .f T' x' y' => T == T' && x == x' && y != y'
  | .g T x y, .g T' x' y' => T == T' && x == x' && y != y'
  | .t a b k, .t a' b' k' => ((a == a' && b == b') || (a == b' && b == a')) && k != k'
  | _, _ => false

/-- Is there a choice of one option in each clause without a conflict? -/
def search : List (List (List Eqn)) → List Eqn → Bool
  | [], _ => true
  | cl :: rest, L =>
    cl.any fun o => (o.all fun e => L.all fun e' => !conflict e e') && search rest (o ++ L)

theorem search_sound (T : Eqn → Prop) (hT : ∀ e e', T e → T e' → conflict e e' = false) :
    ∀ (cls : List (List (List Eqn))) (L : List Eqn), (∀ e ∈ L, T e) →
      (∀ cl ∈ cls, ∃ o ∈ cl, ∀ e ∈ o, T e) → search cls L = true := by
  intro cls
  induction cls with
  | nil => intro L _ _; rfl
  | cons cl rest ih =>
    intro L hL hc
    obtain ⟨o, ho, hoT⟩ := hc cl (by simp)
    simp only [search, List.any_eq_true]
    refine ⟨o, ho, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ih _ ?_ fun c' hc' => hc c' (by simp [hc'])⟩
    · rw [List.all_eq_true]
      intro e he
      rw [List.all_eq_true]
      intro e' he'
      simp [hT e e' (hoT e he) (hL e' he')]
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hoT e h
      · exact hL e h

/-- The six two-sets. -/
def twoSet : Fin 6 → Finset Pt := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

/-- The four possible rows `(a, b, z, d)` of the two-set `{b, z}` with number `k`. -/
def rows : Fin 6 → List (Pt × Pt × Pt × Pt) :=
  ![[(2, 0, 1, 3), (3, 0, 1, 2), (2, 1, 0, 3), (3, 1, 0, 2)],
    [(1, 0, 2, 3), (3, 0, 2, 1), (1, 2, 0, 3), (3, 2, 0, 1)],
    [(1, 0, 3, 2), (2, 0, 3, 1), (1, 3, 0, 2), (2, 3, 0, 1)],
    [(0, 1, 2, 3), (3, 1, 2, 0), (0, 2, 1, 3), (3, 2, 1, 0)],
    [(0, 1, 3, 2), (2, 1, 3, 0), (0, 3, 1, 2), (2, 3, 1, 0)],
    [(0, 2, 3, 1), (1, 2, 3, 0), (0, 3, 2, 1), (1, 3, 2, 0)]]

def rowOpts (k : Fin 6) : Pt × Pt × Pt × Pt → List (List Eqn)
  | (a, b, z, d) =>
    [[.t a b k, .f true z b, .g true a z, .f true b d, .g true d a],
     [.t a b k, .f true z b, .g true a z, .f false z b, .g false a z],
     [.t a b k, .f false b d, .g false d a, .f true b d, .g true d a],
     [.t a b k, .f false b d, .g false d a, .f false z b, .g false a z]]

/-- The clause of the two-set number `k`. -/
def clause (k : Fin 6) : List (List Eqn) := (rows k).flatMap (rowOpts k)

theorem search_none : search [clause 0, clause 1, clause 2, clause 3, clause 4, clause 5] [] = false := by
  decide +kernel

/-- Plant: without the two-set number 5 the search finds a solution, so the search can succeed. -/
theorem search_plant : search [clause 0, clause 1, clause 2, clause 3, clause 4] [] = true := by
  decide +kernel

/-! ### Step 5: each transposition has exactly one `I` atom -/

theorem symmDiff_card : ∀ B Z : Finset Pt, B.card = 2 → Z.card = 2 → (Z ∩ B).card = 1 →
    (symmDiff Z B).card = 2 := by decide +kernel

theorem symmDiff_swap : ∀ (a b : Pt) (Z : Finset Pt), a ≠ b →
    (Z ∩ Z.map (Equiv.swap a b).toEmbedding).card = 1 → Z.card = 2 →
    symmDiff Z (Z.map (Equiv.swap a b).toEmbedding) = {a, b} := by decide +kernel

/-- If every transposition has an `I` atom, then `B ↦ h B Δ B` is injective on two-sets. -/
theorem step5_injective {h : Finset Pt → Finset Pt} (hv : ValidH h) (ha : Admissible h) :
    ∀ B B' : Finset Pt, B.card = 2 → B'.card = 2 → symmDiff (h B) B = symmDiff (h B') B' → B = B' := by
  let φ : {B : Finset Pt // B.card = 2} → {B : Finset Pt // B.card = 2} := fun B =>
    ⟨symmDiff (h B.1) B.1, symmDiff_card _ _ B.2 (hv _ B.2).1 (hv _ B.2).2⟩
  have hs : Function.Surjective φ := by
    rintro ⟨D, hD⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hD
    obtain ⟨Z, hZ, hh⟩ := ha a b hab
    have hB : (Z.map (Equiv.swap a b).toEmbedding).card = 2 := by rw [Finset.card_map, hZ]
    refine ⟨⟨_, hB⟩, Subtype.ext ?_⟩
    have h1 := (hv _ hB).2
    rw [hh] at h1
    change symmDiff (h (Z.map (Equiv.swap a b).toEmbedding)) (Z.map (Equiv.swap a b).toEmbedding) = {a, b}
    rw [hh]
    exact symmDiff_swap a b Z hab h1 hZ
  have hi := Finite.injective_iff_surjective.2 hs
  intro B B' hB hB' he
  exact congrArg Subtype.val (@hi ⟨B, hB⟩ ⟨B', hB'⟩ (Subtype.ext he))

/-- Step 5, uniqueness: for an admissible `h` each transposition has only one `I` atom. -/
theorem step5_unique {h : Finset Pt → Finset Pt} (hv : ValidH h) (ha : Admissible h) {a b : Pt}
    (hab : a ≠ b) {Z Z' : Finset Pt} (hZ : Z.card = 2) (hZ' : Z'.card = 2)
    (h1 : h (Z.map (Equiv.swap a b).toEmbedding) = Z)
    (h2 : h (Z'.map (Equiv.swap a b).toEmbedding) = Z') : Z = Z' := by
  have key : ∀ {Y : Finset Pt}, Y.card = 2 → h (Y.map (Equiv.swap a b).toEmbedding) = Y →
      symmDiff (h (Y.map (Equiv.swap a b).toEmbedding)) (Y.map (Equiv.swap a b).toEmbedding) = {a, b} := by
    intro Y hY hh
    have hB : (Y.map (Equiv.swap a b).toEmbedding).card = 2 := by rw [Finset.card_map, hY]
    have h3 := (hv _ hB).2
    rw [hh] at h3 ⊢
    exact symmDiff_swap a b Y hab h3 hY
  have hB : (Z.map (Equiv.swap a b).toEmbedding).card = 2 := by rw [Finset.card_map, hZ]
  have hB' : (Z'.map (Equiv.swap a b).toEmbedding).card = 2 := by rw [Finset.card_map, hZ']
  have := step5_injective hv ha _ _ hB hB' ((key hZ h1).trans (key hZ' h2).symm)
  rw [← h1, ← h2, this]

/-- Step 5, the rows: the two-set number `k` gives one of its four rows. -/
theorem row_exists : ∀ (k : Fin 6) (Z : Finset Pt), Z.card = 2 → (Z ∩ twoSet k).card = 1 →
    ∃ r ∈ rows k, Distinct4 r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ twoSet k = {r.2.1, r.2.2.1} ∧
      Z = {r.1, r.2.2.1} ∧ symmDiff Z (twoSet k) = {r.1, r.2.1} := by decide +kernel

theorem twoSet_card : ∀ k, (twoSet k).card = 2 := by decide +kernel
theorem twoSet_injective : ∀ k k', twoSet k = twoSet k' → k = k' := by decide +kernel
theorem pair_eq : ∀ a b a' b' : Pt, ((a == a' && b == b') || (a == b' && b == a')) = true →
    ({a, b} : Finset Pt) = {a', b'} := by decide +kernel

/-! ### The finite core -/

theorem coreFinite : CoreFinite := by
  intro h hv ha fP gP fQ gQ hall
  let T : Eqn → Prop
    | .f u x y => (if u then fP else fQ) x = y
    | .g u x y => (if u then gP else gQ) x = y
    | .t a b k => symmDiff (h (twoSet k)) (twoSet k) = {a, b}
  have hT : ∀ e e', T e → T e' → conflict e e' = false := by
    intro e e' h1 h2
    by_contra hc
    rw [Bool.not_eq_false] at hc
    cases e <;> cases e' <;> simp only [conflict, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      Bool.false_eq_true] at hc
    · obtain ⟨⟨rfl, rfl⟩, hy⟩ := hc
      exact hy (h1.symm.trans h2)
    · obtain ⟨⟨rfl, rfl⟩, hy⟩ := hc
      exact hy (h1.symm.trans h2)
    · obtain ⟨hp, hk⟩ := hc
      have hs := pair_eq _ _ _ _ (by simpa using hp)
      refine hk (twoSet_injective _ _ (step5_injective hv ha _ _ (twoSet_card _) (twoSet_card _) ?_))
      exact h1.trans (hs.trans h2.symm)
  have hcl : ∀ k, ∃ o ∈ clause k, ∀ e ∈ o, T e := by
    intro k
    obtain ⟨⟨a, b, z, d⟩, hr, hd, hB, hZ, hs⟩ :=
      row_exists k (h (twoSet k)) (hv _ (twoSet_card k)).1 (hv _ (twoSet_card k)).2
    simp only at hd hB hZ hs
    have hk := hall a b z d hd (by rw [← hB]; exact hZ)
    have mem : ∀ o ∈ rowOpts k (a, b, z, d), o ∈ clause k := fun o ho =>
      List.mem_flatMap.2 ⟨_, hr, ho⟩
    obtain ⟨h1 | h1, h2 | h2⟩ := hk
    · exact ⟨_, mem _ (by simp only [rowOpts]; exact List.mem_cons_self), by
        simp [T, hs, h1.1, h1.2, h2.1, h2.2]⟩
    · exact ⟨_, mem _ (by simp only [rowOpts]; exact List.mem_cons_of_mem _ List.mem_cons_self), by
        simp [T, hs, h1.1, h1.2, h2.1, h2.2]⟩
    · exact ⟨_, mem _ (by
          simp only [rowOpts]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), by
        simp [T, hs, h1.1, h1.2, h2.1, h2.2]⟩
    · exact ⟨_, mem _ (by
          simp only [rowOpts]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self))), by
        simp [T, hs, h1.1, h1.2, h2.1, h2.2]⟩
  have := search_sound T hT [clause 0, clause 1, clause 2, clause 3, clause 4, clause 5] [] (by simp)
    (by
      intro cl hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcl _)
  rw [search_none] at this
  exact Bool.noConfusion this

/-! ### Step 4 and step 6: the graph of a transposition -/

theorem cover4 : ∀ a b z d : Pt, Distinct4 a b z d → ∀ x, x = a ∨ x = b ∨ x = z ∨ x = d := by
  decide +kernel

/-- A vertex set that is closed under adjacency and is not everything makes the graph disconnected. -/
theorem not_connected_of_closed {V : Type*} (H : SimpleGraph V) (S : V → Prop)
    (hS : ∀ x y, H.Adj x y → S x → S y) {x y : V} (hx : S x) (hy : ¬ S y) : ¬ H.Connected := by
  intro hc
  obtain ⟨p⟩ := hc.preconnected x y
  have : ∀ {u v : V}, H.Walk u v → S u → S v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hS _ _ h hu)
  exact hy (this p hx)

/-- The side of the base edge `A_p - C_q`: what it reaches without an `I` atom. -/
def side (p q : Pt) : Atom → Prop
  | .A i => i = p
  | .C i => i = q
  | .I _ => False
  | .P i j => q ≠ i ∧ q ≠ j
  | .Q i j => p ≠ i ∧ p ≠ j

/-- Adjacent present atoms are on the same side, unless an edge leads from the side to an `I` atom. -/
theorem side_iff {c : Choice} (hv : c.Valid) {a b p q : Pt} (hd : Distinct4 a b p q) {x y : Atom}
    (hx : Present c (Equiv.swap a b) x) (hy : Present c (Equiv.swap a b) y) (hxy : Adj1 x y)
    (hI : ∀ Z, y = .I Z → ¬ side p q x) : side p q x ↔ side p q y := by
  obtain ⟨_, hfP, _, hfQ, _⟩ := hv
  have hc := cover4 a b p q hd
  obtain ⟨hab, hap, haq, hbp, hbq, hpq⟩ := hd
  have wa : Equiv.swap a b a = b := Equiv.swap_apply_left a b
  have wb : Equiv.swap a b b = a := Equiv.swap_apply_right a b
  have fixd : ∀ i, Equiv.swap a b i = i → i = p ∨ i = q := by
    intro i hi
    rcases hc i with rfl | rfl | rfl | rfl
    · exact absurd (wa.symm.trans hi) (Ne.symm hab)
    · exact absurd (wb.symm.trans hi) hab
    · exact Or.inl rfl
    · exact Or.inr rfl
  have noP : ∀ (f : Pt → Pt), (∀ x, f x ≠ x) → ∀ i j, i ≠ j → f (Equiv.swap a b i) = j →
      p ≠ i → p ≠ j → q ≠ i → q ≠ j → False := by
    intro f hf i j hij he h1 h2 h3 h4
    rcases hc i with rfl | rfl | rfl | rfl
    · rcases hc j with rfl | rfl | rfl | rfl
      · exact hij rfl
      · rw [wa] at he; exact hf _ he
      · exact h2 rfl
      · exact h4 rfl
    · rcases hc j with rfl | rfl | rfl | rfl
      · rw [wb] at he; exact hf _ he
      · exact hij rfl
      · exact h2 rfl
      · exact h4 rfl
    · exact h1 rfl
    · exact h3 rfl
  cases x with
  | A i =>
    cases y with
    | C j =>
      simp only [Adj1] at hxy
      simp only [side]
      rcases fixd i hx with rfl | rfl <;> rcases fixd j hy with rfl | rfl
      · exact absurd rfl hxy
      · simp
      · constructor
        · intro h; exact absurd h.symm hpq
        · intro h; exact absurd h hpq
      · exact absurd rfl hxy
    | _ => simp [Adj1] at hxy
  | C i => cases y <;> simp [Adj1] at hxy
  | I Z => cases y <;> simp [Adj1] at hxy
  | P i j =>
    obtain ⟨hij, h1, _⟩ := hx
    cases y with
    | C l =>
      simp only [Adj1] at hxy
      simp only [side]
      rcases fixd l hy with rfl | rfl
      · exact ⟨fun h => (noP _ hfP i j hij h1 hxy.1 hxy.2 h.1 h.2).elim, fun h => absurd h hpq⟩
      · exact ⟨fun _ => rfl, fun _ => hxy⟩
    | I Z => exact ⟨fun h => hI Z rfl h, fun h => h.elim⟩
    | _ => simp [Adj1] at hxy
  | Q i j =>
    obtain ⟨hij, h1, _⟩ := hx
    cases y with
    | A l =>
      simp only [Adj1] at hxy
      simp only [side]
      rcases fixd l hy with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => hxy⟩
      · exact ⟨fun h => (noP _ hfQ i j hij h1 h.1 h.2 hxy.1 hxy.2).elim, fun h => absurd h.symm hpq⟩
    | I Z => exact ⟨fun h => hI Z rfl h, fun h => h.elim⟩
    | _ => simp [Adj1] at hxy

/-- If no edge leads from the side of `A_p - C_q` to an `I` atom, the graph is not connected. -/
theorem not_connected_of_side {c : Choice} (hv : c.Valid) {a b p q : Pt} (hd : Distinct4 a b p q)
    (hI : ∀ x Z, Present c (Equiv.swap a b) x → Present c (Equiv.swap a b) (.I Z) → Adj1 x (.I Z) →
      ¬ side p q x) : ¬ (G c (Equiv.swap a b)).Connected := by
  have hp : Equiv.swap a b p = p := Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.1.symm
  have hq : Equiv.swap a b q = q := Equiv.swap_apply_of_ne_of_ne hd.2.2.1.symm hd.2.2.2.2.1.symm
  refine not_connected_of_closed _ (fun v => side p q v.1) ?_
    (x := ⟨.A p, hp⟩) (y := ⟨.A q, hq⟩) rfl (fun h => hd.2.2.2.2.2 (Eq.symm h))
  rintro ⟨x, hx⟩ ⟨y, hy⟩ (h | h) hs
  · exact (side_iff hv hd hx hy h (fun Z e => by subst e; exact hI x Z hx hy h)).1 hs
  · exact (side_iff hv hd hy hx h (fun Z e => by subst e; exact hI y Z hy hx h)).2 hs

/-- The two disjoint base edges `A_p - C_q` and `A_q - C_p` of a transposition with fixed points `p, q`. -/
theorem step4_base_edges (c : Choice) {a b p q : Pt} (hd : Distinct4 a b p q) :
    ∃ x y x' y' : {v : Atom // Present c (Equiv.swap a b) v},
      x.1 = .A p ∧ y.1 = .C q ∧ x'.1 = .A q ∧ y'.1 = .C p ∧
      (G c (Equiv.swap a b)).Adj x y ∧ (G c (Equiv.swap a b)).Adj x' y' := by
  have hp : Equiv.swap a b p = p := Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.1.symm
  have hq : Equiv.swap a b q = q := Equiv.swap_apply_of_ne_of_ne hd.2.2.1.symm hd.2.2.2.2.1.symm
  exact ⟨⟨.A p, hp⟩, ⟨.C q, hq⟩, ⟨.A q, hq⟩, ⟨.C p, hp⟩, rfl, rfl, rfl, rfl,
    Or.inl hd.2.2.2.2.2, Or.inl hd.2.2.2.2.2.symm⟩

theorem complete4 : ∀ a b : Pt, a ≠ b → ∃ p q, Distinct4 a b p q := by decide +kernel

/-- Step 4: if the graph of the transposition `(a b)` is connected, then an `I` atom is present. -/
theorem step4 {c : Choice} (hv : c.Valid) {a b : Pt} (hab : a ≠ b)
    (hc : (G c (Equiv.swap a b)).Connected) :
    ∃ Z : Finset Pt, Z.card = 2 ∧ c.h (Z.map (Equiv.swap a b).toEmbedding) = Z := by
  by_contra hn
  obtain ⟨p, q, hd⟩ := complete4 a b hab
  exact not_connected_of_side hv hd (fun x Z _ hZ _ => (hn ⟨Z, hZ⟩).elim) hc

/-- Step 6 (only if): -/
theorem step6 {c : Choice} (hv : c.Valid) {a b z d : Pt} (hd : Distinct4 a b z d)
    (hu : ∀ Z : Finset Pt, Present c (Equiv.swap a b) (.I Z) → Z = {a, z})
    (hc : (G c (Equiv.swap a b)).Connected) :
    K1 c.fP c.gP c.fQ c.gQ a b z d ∧ K2 c.fP c.gP c.fQ c.gQ a b z d := by
  have hcov := cover4 a b z d hd
  have hd' : Distinct4 a b d z :=
    ⟨hd.1, hd.2.2.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.symm⟩
  have wa : Equiv.swap a b a = b := Equiv.swap_apply_left a b
  have wb : Equiv.swap a b b = a := Equiv.swap_apply_right a b
  have wz : Equiv.swap a b z = z := Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.1.symm
  have wd : Equiv.swap a b d = d := Equiv.swap_apply_of_ne_of_ne hd.2.2.1.symm hd.2.2.2.2.1.symm
  obtain ⟨_, hfP, _, hfQ, _⟩ := id hv
  -- an atom `T_ij` next to `I_{a,z}`: one of `T_ad` (then `X_T`) or `T_zb` (then `Y_T`) or `T_zd`
  have key : ∀ (f g : Pt → Pt), (∀ x, f x ≠ x) → ∀ i j, f (Equiv.swap a b i) = j →
      g (Equiv.swap a b j) = i → i ∈ ({a, z} : Finset Pt) → j ∉ ({a, z} : Finset Pt) →
      (d ≠ i → d ≠ j → YT f g a b z) ∧ (z ≠ i → z ≠ j → XT f g a b d) := by
    intro f g hf i j h1 h2 hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
    rcases hi with rfl | rfl
    · rcases hcov j with rfl | rfl | rfl | rfl
      · exact absurd rfl hj.1
      · rw [wa] at h1; exact absurd h1 (hf _)
      · exact absurd rfl hj.2
      · rw [wa] at h1; rw [wd] at h2
        exact ⟨fun _ h => absurd rfl h, fun _ _ => ⟨h1, h2⟩⟩
    · rcases hcov j with rfl | rfl | rfl | rfl
      · exact absurd rfl hj.1
      · rw [wz] at h1; rw [wb] at h2
        exact ⟨fun _ _ => ⟨h1, h2⟩, fun h _ => absurd rfl h⟩
      · exact absurd rfl hj.2
      · exact ⟨fun _ h => absurd rfl h, fun h _ => absurd rfl h⟩
  constructor
  · by_contra hK
    rw [K1, not_or] at hK
    refine not_connected_of_side hv hd ?_ hc
    intro x Z hx hZ hxZ hs
    obtain rfl := hu Z hZ
    cases x with
    | P i j => exact hK.1 ((key _ _ hfP i j hx.2.1 hx.2.2 hxZ.1 hxZ.2).1 hs.1 hs.2)
    | Q i j => exact hK.2 ((key _ _ hfQ i j hx.2.1 hx.2.2 hxZ.1 hxZ.2).2 hs.1 hs.2)
    | _ => exact hxZ
  · by_contra hK
    rw [K2, not_or] at hK
    refine not_connected_of_side hv hd' ?_ hc
    intro x Z hx hZ hxZ hs
    obtain rfl := hu Z hZ
    cases x with
    | P i j => exact hK.1 ((key _ _ hfP i j hx.2.1 hx.2.2 hxZ.1 hxZ.2).2 hs.1 hs.2)
    | Q i j => exact hK.2 ((key _ _ hfQ i j hx.2.1 hx.2.2 hxZ.1 hxZ.2).1 hs.1 hs.2)
    | _ => exact hxZ

/-! ### The core on the graphs -/

theorem row_map : ∀ a b z d : Pt, Distinct4 a b z d →
    ({a, z} : Finset Pt).map (Equiv.swap a b).toEmbedding = {b, z} ∧ ({a, z} : Finset Pt).card = 2 := by
  decide +kernel

theorem coreStatement : CoreStatement := by
  intro c hv
  by_contra hn
  have hall : ∀ a b : Pt, a ≠ b → (G c (Equiv.swap a b)).Connected := by
    intro a b hab
    by_contra h
    exact hn ⟨a, b, hab, h⟩
  have ha : Admissible c.h := fun a b hab => step4 hv hab (hall a b hab)
  refine coreFinite c.h hv.1 ha c.fP c.gP c.fQ c.gQ ?_
  intro a b z d hd hh
  obtain ⟨hm, hcard⟩ := row_map a b z d hd
  refine step6 hv hd (fun Z hZ => ?_) (hall a b hd.1)
  exact step5_unique hv.1 ha hd.1 hZ.1 hcard hZ.2 (by rw [hm]; exact hh)

section Step3

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem mem_graphComplex {H : SimpleGraph V} {s : Finset V} :
    s ∈ graphComplex H ↔ s.card ≤ 2 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H.Adj x y := by
  simp [graphComplex]

theorem graphComplex_isComplex (H : SimpleGraph V) : F1.IsComplex (graphComplex H) := by
  refine ⟨by simp [mem_graphComplex], fun s hs t ht => ?_⟩
  rw [mem_graphComplex] at hs ⊢
  exact ⟨(Finset.card_le_card ht).trans hs.1, fun x hx y hy => hs.2 x (ht hx) y (ht hy)⟩

theorem vertex_mem (H : SimpleGraph V) (v : V) : {v} ∈ graphComplex H := by
  rw [mem_graphComplex]
  refine ⟨by simp, fun x hx y hy hxy => ?_⟩
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

theorem edge_mem {H : SimpleGraph V} {u v : V} (h : H.Adj u v) : {u, v} ∈ graphComplex H := by
  rw [mem_graphComplex]
  refine ⟨Finset.card_le_two, fun x hx y hy hxy => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact h
  · exact h.symm
  · exact absurd rfl hxy

omit [Fintype V] in
theorem link_empty (X : Finset (Finset V)) : F1.link X ∅ = X := by
  simp [F1.link]

omit [Fintype V] [LinearOrder V] in
theorem card_le_of_mem {X : Finset (Finset V)} {s : Finset V} (hs : s ∈ X) :
    (s.card : ℤ) ≤ F1.dim X + 1 := by
  have := Finset.le_sup (f := Finset.card) hs
  unfold F1.dim
  omega

omit [Fintype V] in
/-- Homology is trivial when every cycle is a boundary. -/
theorem homology_subsingleton_iff (X : Finset (Finset V)) (n : ℤ) :
    Subsingleton (F1.homology X n) ↔
      ∀ c, F1.bd X n (n - 1) c = 0 → c ∈ LinearMap.range (F1.bd X (n + 1) n) := by
  constructor
  · intro h c hc
    have h0 := (Submodule.Quotient.mk_eq_zero
      ((LinearMap.range (F1.bd X (n + 1) n)).comap (LinearMap.ker (F1.bd X n (n - 1))).subtype)
      (x := ⟨c, hc⟩)).1 (h.elim _ _)
    exact h0
  · intro h
    refine subsingleton_of_forall_eq 0 fun q => ?_
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2 (h c hc)

omit [Fintype V] in
/-- The boundary of the basis chain of the face `s` is the column of `s`. -/
theorem bd_single (X : Finset (Finset V)) (m n : ℤ) (s : F1.faces X m) (t : F1.faces X n) :
    F1.bd X m n (Pi.single s 1) t = F1.bdMatrix X m n t s := by
  simp [F1.bd]

omit [Fintype V] in
/-- A face of dimension `0` is a vertex, and its boundary is the empty face with coefficient `1`. -/
theorem bdMatrix_vertex (X : Finset (Finset V)) (t : F1.faces X (0 - 1)) (s : F1.faces X 0) :
    F1.bdMatrix X 0 (0 - 1) t s = 1 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨s, hs⟩ := s
  simp only [F1.faces, Finset.mem_filter] at ht hs
  have h0 : t = ∅ := by
    rw [← Finset.card_eq_zero]; omega
  have h1 : s.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
  subst h0
  simp [F1.bdMatrix, F1.sign, Finset.filter_singleton]

omit [Fintype V] in
/-- Below degree `0` the reduced homology of a complex vanishes below its dimension. -/
theorem homology_neg {X : Finset (Finset V)} (hX : F1.IsComplex X) {i : ℤ} (hi : i ≤ -1)
    (hd : i < F1.dim X) : Subsingleton (F1.homology X i) := by
  rw [homology_subsingleton_iff]
  intro c _
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have : IsEmpty (F1.faces X i) := ⟨fun ⟨s, hs⟩ => by
      simp only [F1.faces, Finset.mem_filter] at hs
      omega⟩
    rw [Subsingleton.elim c 0]
    exact Submodule.zero_mem _
  · -- a vertex exists
    have hsup : 0 < X.sup Finset.card := by
      unfold F1.dim at hd; omega
    obtain ⟨s, hs, hpos⟩ := (Finset.lt_sup_iff).1 hsup
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
    have hvX : {v} ∈ X := hX.2 s hs _ (by simpa using hv)
    let s0 : F1.faces X (-1 + 1) := ⟨{v}, by simp [F1.faces, hvX]⟩
    let t0 : F1.faces X (-1) := ⟨∅, by simp [F1.faces, hX.1]⟩
    refine ⟨c t0 • Pi.single s0 1, ?_⟩
    rw [map_smul]
    funext t
    have ht : t = t0 := by
      obtain ⟨t, ht⟩ := t
      simp only [F1.faces, Finset.mem_filter] at ht
      apply Subtype.ext
      change t = ∅
      rw [← Finset.card_eq_zero]; omega
    subst ht
    have h1 : F1.bd X (-1 + 1) (-1) (Pi.single s0 1) t0 = 1 := by
      rw [bd_single]
      exact bdMatrix_vertex X t0 s0
    rw [Pi.smul_apply, h1, smul_eq_mul, mul_one]

/-- The vertex `v` as a face of dimension `0`. -/
def vf (H : SimpleGraph V) (v : V) : F1.faces (graphComplex H) 0 :=
  ⟨{v}, by simp [F1.faces, vertex_mem]⟩

theorem vf_surjective (H : SimpleGraph V) : Function.Surjective (vf H) := by
  rintro ⟨s, hs⟩
  have h := (Finset.mem_filter.1 hs).2
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by omega)
  exact ⟨v, rfl⟩

theorem vf_injective (H : SimpleGraph V) : Function.Injective (vf H) := by
  intro u v h
  exact Finset.singleton_injective (congrArg Subtype.val h)

/-- The edge `u < v` as a face of dimension `1`. -/
def ef {H : SimpleGraph V} {u v : V} (h : H.Adj u v) : F1.faces (graphComplex H) (0 + 1) :=
  ⟨{u, v}, by
    rw [F1.faces, Finset.mem_filter]
    exact ⟨edge_mem h, by rw [Finset.card_pair h.ne]; norm_num⟩⟩

/-- The boundary of the edge `u < v` is `[v] - [u]`. -/
theorem bd_edge {H : SimpleGraph V} {u v : V} (h : H.Adj u v) (huv : u < v) :
    F1.bd (graphComplex H) (0 + 1) 0 (Pi.single (ef h) 1) =
      Pi.single (vf H v) 1 - Pi.single (vf H u) 1 := by
  funext t
  obtain ⟨w, rfl⟩ := vf_surjective H t
  rw [bd_single]
  have hne : u ≠ v := huv.ne
  have e1 : ({u, v} : Finset V).erase u = {v} := by
    rw [Finset.erase_insert]; simpa using hne
  have e2 : ({u, v} : Finset V).erase v = {u} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using hne.symm
  have s1 : F1.sign ({u, v} : Finset V) u = 1 := by
    have : ({u, v} : Finset V).filter (fun x => x < u) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl)
      · exact lt_irrefl _
      · exact huv.asymm
    simp [F1.sign, this]
  have s2 : F1.sign ({u, v} : Finset V) v = -1 := by
    have : ({u, v} : Finset V).filter (fun x => x < v) = {u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd h (lt_irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, huv⟩
    simp [F1.sign, this]
  change (∑ x ∈ ({u, v} : Finset V), if ({u, v} : Finset V).erase x = {w} then
    F1.sign ({u, v} : Finset V) x else 0) = _
  rw [Finset.sum_pair hne, e1, e2, s1, s2]
  simp only [Pi.sub_apply, Pi.single_apply, (vf_injective H).eq_iff, Finset.singleton_inj]
  by_cases h1 : v = w
  · subst h1; simp [hne, hne.symm]
  · by_cases h2 : u = w
    · subst h2; simp [hne, hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Every face of dimension `1` is an edge `u < v`. -/
theorem ef_surjective (H : SimpleGraph V) (s : F1.faces (graphComplex H) (0 + 1)) :
    ∃ u v, ∃ h : H.Adj u v, u < v ∧ s = ef h := by
  obtain ⟨s, hs⟩ := s
  have hm := Finset.mem_filter.1 hs
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (show s.card = 2 by have := hm.2; omega)
  have hadj : H.Adj u v := (mem_graphComplex.1 hm.1).2 u (by simp) v (by simp) huv
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨u, v, hadj, h, rfl⟩
  · exact ⟨v, u, hadj.symm, h, Subtype.ext (Finset.pair_comm u v)⟩

/-- The difference of two reachable vertices is a boundary. -/
theorem single_sub_mem {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    (Pi.single (vf H v) 1 - Pi.single (vf H u) 1 : F1.Chains (graphComplex H) 0) ∈
      LinearMap.range (F1.bd (graphComplex H) (0 + 1) 0) := by
  induction p with
  | nil => simp
  | @cons a b c h _ ih =>
    have h1 : (Pi.single (vf H b) 1 - Pi.single (vf H a) 1 : F1.Chains (graphComplex H) 0) ∈
        LinearMap.range (F1.bd (graphComplex H) (0 + 1) 0) := by
      rcases lt_or_gt_of_ne h.ne with hl | hl
      · exact ⟨_, bd_edge h hl⟩
      · have hm : (Pi.single (vf H a) 1 - Pi.single (vf H b) 1 : F1.Chains (graphComplex H) 0) ∈
            LinearMap.range (F1.bd (graphComplex H) (0 + 1) 0) := ⟨_, bd_edge h.symm hl⟩
        have := Submodule.neg_mem _ hm
        rwa [neg_sub] at this
    have := Submodule.add_mem _ ih h1
    rwa [sub_add_sub_cancel] at this

/-- The degree-`0` part of step 3: `H~_0 = 0` for a connected graph. -/
theorem homology_zero_of_connected {H : SimpleGraph V} (hc : H.Connected) :
    Subsingleton (F1.homology (graphComplex H) 0) := by
  rw [homology_subsingleton_iff]
  intro c hcyc
  obtain ⟨v0⟩ := hc.nonempty
  have hsum : ∑ s, c s = 0 := by
    let t0 : F1.faces (graphComplex H) (0 - 1) :=
      ⟨∅, by simp [F1.faces, (graphComplex_isComplex H).1]⟩
    have h : ∑ s, F1.bdMatrix (graphComplex H) 0 (0 - 1) t0 s * c s = 0 := congrFun hcyc t0
    simpa only [bdMatrix_vertex, one_mul] using h
  have hdec : c = ∑ s, c s • (Pi.single s 1 - Pi.single (vf H v0) 1 : F1.Chains (graphComplex H) 0) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdec]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  obtain ⟨v, rfl⟩ := vf_surjective H s
  obtain ⟨p⟩ := hc.preconnected v0 v
  exact single_sub_mem p

/-- `H~_0 = 0` makes every two vertices reachable. -/
theorem reachable_of_homology_zero {H : SimpleGraph V}
    (h0 : Subsingleton (F1.homology (graphComplex H) 0)) (x y : V) : H.Reachable x y := by
  classical
  rw [homology_subsingleton_iff] at h0
  -- the indicator of the component of `x`, as a functional on the 0-chains
  let χ : F1.faces (graphComplex H) 0 → ℤ := fun s => if ∃ v ∈ s.1, H.Reachable x v then 1 else 0
  let ψ : F1.Chains (graphComplex H) 0 →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ χ
  have hψ : ∀ v, ψ (Pi.single (vf H v) 1) = if H.Reachable x v then 1 else 0 := by
    intro v
    simp only [ψ]
    rw [Fintype.linearCombination_apply_single, one_smul]
    simp [χ, vf]
  have hzero : ψ ∘ₗ F1.bd (graphComplex H) (0 + 1) 0 = 0 := by
    refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
    obtain ⟨u, v, h, hl, rfl⟩ := ef_surjective H s
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.zero_apply]
    rw [bd_edge h hl, map_sub, hψ, hψ]
    have : H.Reachable x v ↔ H.Reachable x u :=
      ⟨fun r => r.trans h.symm.reachable, fun r => r.trans h.reachable⟩
    simp [this]
  have hcyc : F1.bd (graphComplex H) 0 (0 - 1)
      (Pi.single (vf H y) 1 - Pi.single (vf H x) 1) = 0 := by
    funext t
    rw [map_sub, Pi.sub_apply, bd_single, bd_single, bdMatrix_vertex, bdMatrix_vertex]
    simp
  obtain ⟨e, he⟩ := h0 _ hcyc
  have h1 : ψ (F1.bd (graphComplex H) (0 + 1) 0 e) = 0 := by
    rw [← LinearMap.comp_apply, hzero, LinearMap.zero_apply]
  rw [he, map_sub, hψ, hψ, ite_eq_left (SimpleGraph.Reachable.refl x)] at h1
  by_contra hn
  rw [ite_eq_right hn] at h1
  norm_num at h1

/-- Step 3: a graph is Cohen-Macaulay over `ℤ` if and only if it has no edge or it is connected. -/
theorem step3 (H : SimpleGraph V) :
    F1.IsCM (graphComplex H) ↔ (∀ x y, ¬ H.Adj x y) ∨ H.Connected := by
  constructor
  · rintro ⟨_, hcm⟩
    by_cases he : ∀ x y, ¬ H.Adj x y
    · exact Or.inl he
    · push Not at he
      obtain ⟨u, v, h⟩ := he
      right
      have h0 := hcm ∅ (graphComplex_isComplex H).1 0 (by
        rw [link_empty]
        have := card_le_of_mem (edge_mem h)
        rw [Finset.card_pair h.ne] at this
        push_cast at this; omega)
      rw [link_empty] at h0
      exact { preconnected := reachable_of_homology_zero h0, nonempty := ⟨u⟩ }
  · intro hor
    refine ⟨graphComplex_isComplex H, fun s hs i hi => ?_⟩
    have hlc : F1.IsComplex (F1.link (graphComplex H) s) := by
      refine ⟨by simp [F1.link, (graphComplex_isComplex H).1, hs], fun t ht r hr => ?_⟩
      simp only [F1.link, Finset.mem_filter] at ht ⊢
      exact ⟨(graphComplex_isComplex H).2 t ht.1 r hr, ht.2.1.mono_left hr,
        (graphComplex_isComplex H).2 _ ht.2.2 _ (Finset.union_subset_union_left hr)⟩
    rcases lt_or_ge i 0 with hneg | hpos
    · exact homology_neg hlc (by omega) hi
    · -- a face of the link with two vertices exists, so `s` is empty and the graph has an edge
      have hsup : 1 < (F1.link (graphComplex H) s).sup Finset.card := by
        unfold F1.dim at hi; omega
      obtain ⟨t, ht, htc⟩ := Finset.lt_sup_iff.1 hsup
      simp only [F1.link, Finset.mem_filter] at ht
      have hu := (mem_graphComplex.1 ht.2.2).1
      rw [Finset.card_union_of_disjoint ht.2.1] at hu
      have hs0 : s = ∅ := by rw [← Finset.card_eq_zero]; omega
      subst hs0
      rw [link_empty] at hi ⊢
      have hi0 : i = 0 := by
        have : (graphComplex H).sup Finset.card ≤ 2 :=
          Finset.sup_le fun r hr => (mem_graphComplex.1 hr).1
        unfold F1.dim at hi; omega
      subst hi0
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 htc
      rcases hor with hno | hconn
      · exact absurd ((mem_graphComplex.1 ht.1).2 x hx y hy hxy) (hno x y)
      · exact homology_zero_of_connected hconn

end Step3

/-! ### The core for Cohen-Macaulay complexes, and the open bridge -/

section Bridge

variable [LinearOrder Atom]

theorem core_not_isCM (c : Choice) (hv : c.Valid) :
    ∃ i j : Pt, i ≠ j ∧ ¬ F1.IsCM (graphComplex (G c (Equiv.swap i j))) := by
  obtain ⟨i, j, hij, hn⟩ := coreStatement c hv
  refine ⟨i, j, hij, fun hcm => ?_⟩
  rcases (step3 _).1 hcm with h | h
  · obtain ⟨p, q, hd⟩ := complete4 i j hij
    obtain ⟨x, y, _, _, _, _, _, _, hadj, _⟩ := step4_base_edges c hd
    exact h x y hadj
  · exact hn h

/-- What the bridge gives: with it, every `u`-choice fails at some transposition. -/
theorem nonsplit_of_bridge {R U : Type*} [LinearOrder U] (K : R → Equiv.Perm Pt → Finset (Finset U))
    (hK : BridgeOpen K) (ρ : R) : ∃ i j : Pt, i ≠ j ∧ ¬ F1.IsCM (K ρ (Equiv.swap i j)) := by
  obtain ⟨c, hv, hc⟩ := hK ρ
  obtain ⟨i, j, hij, hn⟩ := core_not_isCM c hv
  exact ⟨i, j, hij, fun h => hn (hc i j hij h)⟩

end Bridge

/-! ### Plants: the statements are not empty -/

/-- An admissible map `h` (a value for each two-set; other sets do not matter). -/
def hPlant : Finset Pt → Finset Pt := fun B =>
  if B = {0, 1} then {0, 2} else if B = {0, 2} then {0, 3} else if B = {0, 3} then {1, 3} else
  if B = {1, 2} then {2, 3} else if B = {1, 3} then {0, 1} else {0, 3}

/-- Plant: So the six rows are needed, and the hypotheses of `CoreFinite` can be met. -/
theorem plant_five_rows : ∃ (h : Finset Pt → Finset Pt) (fP gP fQ gQ : Pt → Pt),
    Choice.Valid ⟨h, fP, gP, fQ, gQ⟩ ∧ Admissible h ∧
    ∀ a b z d : Pt, Distinct4 a b z d → h {b, z} = {a, z} → ({b, z} : Finset Pt) ≠ {2, 3} →
      K1 fP gP fQ gQ a b z d ∧ K2 fP gP fQ gQ a b z d := by
  refine ⟨hPlant, ![1, 3, 1, 0], ![1, 3, 0, 2], ![1, 3, 1, 0], ![1, 3, 0, 2], ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    decide +kernel

/-- A choice whose graph at the transposition `(0 1)` is a path with seven vertices. -/
def cPlant : Choice where
  h := fun B => if B = {0, 1} then {0, 2} else if B = {0, 2} then {0, 1} else if B = {0, 3} then {0, 1} else
    if B = {1, 2} then {0, 2} else if B = {1, 3} then {0, 1} else {0, 2}
  fP := ![1, 3, 1, 0]
  gP := ![2, 0, 0, 0]
  fQ := ![1, 0, 0, 0]
  gQ := ![1, 0, 0, 0]

/-- Plant: a valid choice can give a connected graph at a transposition, so "not connected" is not automatic. -/
theorem plant_connected : cPlant.Valid ∧ (G cPlant (Equiv.swap 0 1)).Connected := by
  have hA2 : Present cPlant (Equiv.swap 0 1) (.A 2) := by simp only [Present]; decide +kernel
  have hA3 : Present cPlant (Equiv.swap 0 1) (.A 3) := by simp only [Present]; decide +kernel
  have hC2 : Present cPlant (Equiv.swap 0 1) (.C 2) := by simp only [Present]; decide +kernel
  have hC3 : Present cPlant (Equiv.swap 0 1) (.C 3) := by simp only [Present]; decide +kernel
  have hI : Present cPlant (Equiv.swap 0 1) (.I {0, 2}) := by simp only [Present]; decide +kernel
  have hP1 : Present cPlant (Equiv.swap 0 1) (.P 2 1) := by simp only [Present]; decide +kernel
  have hP2 : Present cPlant (Equiv.swap 0 1) (.P 0 3) := by simp only [Present]; decide +kernel
  have hall : ∀ x, Present cPlant (Equiv.swap 0 1) x → x = .A 2 ∨ x = .A 3 ∨ x = .C 2 ∨ x = .C 3 ∨
      x = .I {0, 2} ∨ x = .P 2 1 ∨ x = .P 0 3 := by
    intro x
    cases x <;> simp only [Present] <;> decide +kernel +revert
  have e1 : (G cPlant (Equiv.swap 0 1)).Adj ⟨_, hP1⟩ ⟨_, hI⟩ :=
    Or.inl (show (2 : Pt) ∈ ({0, 2} : Finset Pt) ∧ (1 : Pt) ∉ ({0, 2} : Finset Pt) by decide)
  have e2 : (G cPlant (Equiv.swap 0 1)).Adj ⟨_, hP2⟩ ⟨_, hI⟩ :=
    Or.inl (show (0 : Pt) ∈ ({0, 2} : Finset Pt) ∧ (3 : Pt) ∉ ({0, 2} : Finset Pt) by decide)
  have e3 : (G cPlant (Equiv.swap 0 1)).Adj ⟨_, hC3⟩ ⟨_, hP1⟩ :=
    Or.inr (show (3 : Pt) ≠ 2 ∧ (3 : Pt) ≠ 1 by decide)
  have e4 : (G cPlant (Equiv.swap 0 1)).Adj ⟨_, hC2⟩ ⟨_, hP2⟩ :=
    Or.inr (show (2 : Pt) ≠ 0 ∧ (2 : Pt) ≠ 3 by decide)
  have e5 : (G cPlant (Equiv.swap 0 1)).Adj ⟨_, hA2⟩ ⟨_, hC3⟩ := Or.inl (show (2 : Pt) ≠ 3 by decide)
  have e6 : (G cPlant (Equiv.swap 0 1)).Adj ⟨_, hA3⟩ ⟨_, hC2⟩ := Or.inl (show (3 : Pt) ≠ 2 by decide)
  have r1 := e1.reachable
  have r2 := e2.reachable
  have r3 := e3.reachable.trans r1
  have r4 := e4.reachable.trans r2
  have r5 := e5.reachable.trans r3
  have r6 := e6.reachable.trans r4
  have hr : ∀ x, (G cPlant (Equiv.swap 0 1)).Reachable x ⟨_, hI⟩ := by
    rintro ⟨x, hx⟩
    rcases hall x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [r5, r6, r4, r3, SimpleGraph.Reachable.refl _, r1, r2]
  refine ⟨⟨?_, ?_⟩, { preconnected := fun x y => (hr x).trans (hr y).symm, nonempty := ⟨⟨_, hI⟩⟩ }⟩ <;>
    decide +kernel

theorem step3Statement : Step3Statement := fun _ _ _ H => step3 H

theorem step4Statement : Step4Statement := by
  intro c hv a b p q hd
  have fixd : ∀ a b p q : Pt, Distinct4 a b p q → ∀ i, Equiv.swap a b i = i ↔ i = p ∨ i = q := by
    decide +kernel
  exact ⟨step4_base_edges c hd, fun i => ⟨fixd a b p q hd i, fixd a b p q hd i⟩, fun hc => step4 hv hd.1 hc⟩

theorem step5Statement : Step5Statement := by
  intro c hv ha
  constructor
  · intro a b hab
    obtain ⟨Z, hZ⟩ := ha a b hab
    exact ⟨Z, hZ, fun Z' hZ' => step5_unique hv.1 ha hab hZ'.1 hZ.1 hZ'.2 hZ.2⟩
  · intro B hB
    have hk : ∀ B : Finset Pt, B.card = 2 → ∃ k, B = twoSet k := by decide +kernel
    obtain ⟨k, rfl⟩ := hk B hB
    obtain ⟨⟨a, b, z, d⟩, _, hd, hS, hZ, _⟩ := row_exists k (c.h (twoSet k)) (hv.1 _ hB).1 (hv.1 _ hB).2
    obtain ⟨hm, hcard⟩ := row_map a b z d hd
    refine ⟨a, b, z, d, hd, hS, hZ, hcard, ?_⟩
    rw [hm, ← hS]
    exact hZ

theorem step6Statement : Step6Statement := fun _ hv _ _ _ _ hd hu hc => step6 hv hd hu hc

theorem coreCMStatement : CoreCMStatement := fun c hv => core_not_isCM c hv

theorem fromBridgeStatement : FromBridgeStatement := fun _ _ _ K hK ρ => nonsplit_of_bridge K hK ρ

end L85NonsplitCore

namespace L85Bridge

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ### `H~_0 = 0` leaves no closed set of vertices -/

section Separation

open L85NonsplitCore

variable {V : Type*} [LinearOrder V]

/-- The boundary of an edge `u < v` of a complex, at a vertex. -/
theorem bd_edge_gen (X : Finset (Finset V)) {u v : V} (huv : u < v) (he : ({u, v} : Finset V) ∈ F1.faces X (0 + 1))
    (t : F1.faces X 0) :
    F1.bd X (0 + 1) 0 (Pi.single ⟨{u, v}, he⟩ 1) t =
      (if t.1 = {v} then 1 else 0) - (if t.1 = {u} then 1 else 0) := by
  rw [bd_single]
  have hne : u ≠ v := huv.ne
  have e1 : ({u, v} : Finset V).erase u = {v} := by
    rw [Finset.erase_insert]; simpa using hne
  have e2 : ({u, v} : Finset V).erase v = {u} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using hne.symm
  have s1 : F1.sign ({u, v} : Finset V) u = 1 := by
    have : ({u, v} : Finset V).filter (fun x => x < u) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl)
      · exact lt_irrefl _
      · exact huv.asymm
    simp [F1.sign, this]
  have s2 : F1.sign ({u, v} : Finset V) v = -1 := by
    have : ({u, v} : Finset V).filter (fun x => x < v) = {u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd h (lt_irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, huv⟩
    simp [F1.sign, this]
  change (∑ x ∈ ({u, v} : Finset V), if ({u, v} : Finset V).erase x = t.1 then
    F1.sign ({u, v} : Finset V) x else 0) = _
  rw [Finset.sum_pair hne, e1, e2, s1, s2]
  simp only [eq_comm (a := t.1)]
  split_ifs <;> simp

/-- If `H~_0(X; ℤ) = 0`, then a set of vertices that is closed under the edges of `X` and holds one vertex of `X`
holds every vertex of `X`. -/
theorem closed_of_homology_zero (X : Finset (Finset V)) (hX : F1.IsComplex X) (h0 : Subsingleton (F1.homology X 0)) (S : V → Prop)
    (hS : ∀ u v, u ≠ v → ({u, v} : Finset V) ∈ X → S u → S v) {a b : V} (ha : {a} ∈ X) (hb : {b} ∈ X) (hSa : S a) :
    S b := by
  classical
  rw [homology_subsingleton_iff] at h0
  have hfa : ({a} : Finset V) ∈ F1.faces X 0 := Finset.mem_filter.2 ⟨ha, by simp⟩
  have hfb : ({b} : Finset V) ∈ F1.faces X 0 := Finset.mem_filter.2 ⟨hb, by simp⟩
  let χ : F1.faces X 0 → ℤ := fun s => if ∃ v ∈ s.1, S v then 1 else 0
  let ψ : F1.Chains X 0 →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ χ
  have hψ : ∀ c, ψ c = ∑ t, c t * χ t := fun c => by simp [ψ, Fintype.linearCombination_apply]
  have hpick : ∀ (w : V) (hw : ({w} : Finset V) ∈ F1.faces X 0),
      ∑ t : F1.faces X 0, (if t.1 = {w} then (1 : ℤ) else 0) * χ t = if S w then 1 else 0 := by
    intro w hw
    rw [Finset.sum_eq_single (⟨{w}, hw⟩ : F1.faces X 0)]
    · simp [χ]
    · intro t _ ht
      rw [ite_eq_right (fun e => ht (Subtype.ext e)), zero_mul]
    · simp
  have hzero : ψ ∘ₗ F1.bd X (0 + 1) 0 = 0 := by
    refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
    obtain ⟨s, hs⟩ := s
    have hm := Finset.mem_filter.1 hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (show s.card = 2 by have := hm.2; omega)
    wlog hl : u < v generalizing u v with H
    · have hvu : v < u := lt_of_le_of_ne (not_lt.1 hl) huv.symm
      have h1 := H v u huv.symm (by rw [Finset.pair_comm]; exact hs) (by rw [Finset.pair_comm]; exact hm) hvu
      have e : (⟨{u, v}, hs⟩ : F1.faces X (0 + 1)) = ⟨{v, u}, by rw [Finset.pair_comm]; exact hs⟩ :=
        Subtype.ext (Finset.pair_comm u v)
      rw [e]; exact h1
    have hu : ({u} : Finset V) ∈ F1.faces X 0 := Finset.mem_filter.2 ⟨hX.2 _ hm.1 _ (by simp), by simp⟩
    have hv : ({v} : Finset V) ∈ F1.faces X 0 := Finset.mem_filter.2 ⟨hX.2 _ hm.1 _ (by simp), by simp⟩
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.zero_apply]
    rw [hψ]
    simp only [bd_edge_gen X hl hs, sub_mul, Finset.sum_sub_distrib]
    rw [hpick v hv, hpick u hu]
    have : S v ↔ S u := ⟨hS v u huv.symm (by rw [Finset.pair_comm]; exact hm.1), hS u v huv hm.1⟩
    simp [this]
  have hcyc : F1.bd X 0 (0 - 1) (Pi.single ⟨{b}, hfb⟩ 1 - Pi.single ⟨{a}, hfa⟩ 1) = 0 := by
    funext t
    rw [map_sub, Pi.sub_apply, bd_single, bd_single, bdMatrix_vertex, bdMatrix_vertex]
    simp
  obtain ⟨e, he⟩ := h0 _ hcyc
  have h1 : ψ (F1.bd X (0 + 1) 0 e) = 0 := by
    rw [← LinearMap.comp_apply, hzero, LinearMap.zero_apply]
  rw [he, map_sub, hψ, hψ] at h1
  have hs1 : ∀ (w : V) (hw : ({w} : Finset V) ∈ F1.faces X 0),
      ∑ t, (Pi.single (⟨{w}, hw⟩ : F1.faces X 0) (1 : ℤ) : F1.Chains X 0) t * χ t = if S w then 1 else 0 := by
    intro w hw
    rw [← hpick w hw]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.single_apply]
    simp only [Subtype.ext_iff]
  rw [hs1, hs1, ite_eq_left hSa] at h1
  by_contra hn
  rw [ite_eq_right hn] at h1
  norm_num at h1

end Separation

/-! ### Vectors of a block with a rational Cartan matrix -/

section Block

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}

/-- The nodes `ν 0, ..., ν (n-1)` form a union of components with Cartan matrix `C`. -/
structure Block (M : CoxeterMatrix B) (ν : Fin n → B) (C : Fin n → Fin n → ℚ) : Prop where
  inj : Function.Injective ν
  cart : ∀ i j, 2 * -Real.cos (Real.pi / (M (ν i) (ν j) : ℝ)) = (C i j : ℝ)
  off : ∀ b, b ∉ Set.range ν → ∀ j, M b (ν j) = 2

/-- The vector with coordinates `x` on the block. -/
noncomputable def emV (ν : Fin n → B) (x : Fin n → ℚ) : B →₀ ℝ := ∑ i, Finsupp.single (ν i) (x i : ℝ)

def reflQ (C : Fin n → Fin n → ℚ) (i : Fin n) (x : Fin n → ℚ) : Fin n → ℚ :=
  fun k => if k = i then x k - ∑ j, C i j * x j else x k

def prodQ (C : Fin n → Fin n → ℚ) (col : Fin n → Bool) (ε : Bool) (x : Fin n → ℚ) : Fin n → ℚ :=
  fun k => if col k = ε then x k - ∑ j, C k j * x j else x k

variable {M : CoxeterMatrix B} {ν : Fin n → B} {C : Fin n → Fin n → ℚ}

theorem emV_on (hb : Block M ν C) (x : Fin n → ℚ) (i : Fin n) : emV ν x (ν i) = (x i : ℝ) := by
  rw [emV, Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact ite_eq_right (fun h => hj (hb.inj h))
  · simp

theorem emV_off (x : Fin n → ℚ) {b : B} (h : b ∉ Set.range ν) : emV ν x b = 0 := by
  rw [emV, Finset.sum_apply']
  simp only [Finsupp.single_apply]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun e => h ⟨j, e⟩)

theorem emV_inj (hb : Block M ν C) {x y : Fin n → ℚ} (h : emV ν x = emV ν y) : x = y := by
  funext i
  have := congrArg (fun v : B →₀ ℝ => v (ν i)) h
  simp only [emV_on hb] at this
  exact_mod_cast this

theorem emV_neg (x : Fin n → ℚ) : emV ν (-x) = -emV ν x := by
  simp [emV, Finsupp.single_neg]

theorem emV_sub (x y : Fin n → ℚ) : emV ν (x - y) = emV ν x - emV ν y := by
  simp [emV, Finsupp.single_sub]

theorem emV_add (x y : Fin n → ℚ) : emV ν (x + y) = emV ν x + emV ν y := by
  simp [emV, Finsupp.single_add, Finset.sum_add_distrib]

theorem emV_single (i : Fin n) : emV ν (Pi.single i 1) = simpleRoot (ν i) := by
  unfold emV simpleRoot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem ext_block (hb : Block M ν C) {v : B →₀ ℝ} {x : Fin n → ℚ} (h1 : ∀ i, v (ν i) = (x i : ℝ))
    (h2 : ∀ b, b ∉ Set.range ν → v b = 0) : v = emV ν x := by
  ext b
  by_cases h : b ∈ Set.range ν
  · obtain ⟨i, rfl⟩ := h
    rw [h1, emV_on hb]
  · rw [h2 b h, emV_off x h]

theorem form_emV_on (hb : Block M ν C) (x : Fin n → ℚ) (i : Fin n) :
    2 * CoxeterMatrix.geometricForm M (simpleRoot (ν i)) (emV ν x) = ((∑ j, C i j * x j : ℚ) : ℝ) := by
  rw [simpleRoot, HXBRGAux.form_single, emV, map_sum, Finset.mul_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.linearCombination_single, smul_eq_mul, Rat.cast_mul, ← hb.cart]
  ring

theorem form_emV_off (hb : Block M ν C) (x : Fin n → ℚ) {b : B} (h : b ∉ Set.range ν) :
    CoxeterMatrix.geometricForm M (simpleRoot b) (emV ν x) = 0 := by
  rw [simpleRoot, HXBRGAux.form_single, emV, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.linearCombination_single, hb.off b h j]
  simp [Real.cos_pi_div_two]

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

theorem simple_emV_on (hb : Block M ν C) (x : Fin n → ℚ) (i : Fin n) :
    CoxeterSystem.geometricRepresentation cs (cs.simple (ν i)) (emV ν x) = emV ν (reflQ C i x) := by
  apply ext_block hb
  · intro k
    rw [HXBRGAux.grep_simple, HXBRGAux.refl_apply]
    have := form_emV_on hb x i
    rw [simpleRoot] at this
    rw [this, Finsupp.sub_apply, Finsupp.smul_apply, emV_on hb, reflQ]
    by_cases h : k = i
    · subst h; simp
    · rw [ite_eq_right h, Finsupp.single_apply, ite_eq_right (fun e => h (hb.inj e).symm)]; simp
  · intro b h
    rw [HXBRGAux.grep_simple, HXBRGAux.refl_apply, Finsupp.sub_apply, Finsupp.smul_apply, emV_off x h,
      Finsupp.single_apply, ite_eq_right (fun e => h ⟨i, e⟩)]
    simp

theorem simple_emV_off (hb : Block M ν C) (x : Fin n → ℚ) {b : B} (h : b ∉ Set.range ν) :
    CoxeterSystem.geometricRepresentation cs (cs.simple b) (emV ν x) = emV ν x := by
  rw [HXBRGAux.grep_simple, HXBRGAux.refl_apply]
  have := form_emV_off hb x h
  rw [simpleRoot] at this
  rw [this]; simp

theorem prod_emV (hb : Block M ν C) (χ : Bicolouring cs) {col : Fin n → Bool} (hc : ∀ i, χ.colour (ν i) = col i)
    (ε : Bool) (x : Fin n → ℚ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod ε) (emV ν x) = emV ν (prodQ C col ε x) := by
  apply ext_block hb
  · intro k
    rw [F61.RankApi.IndepAux.prodX_coord, hc, form_emV_on hb, emV_on hb, prodQ]
    split_ifs <;> simp
  · intro b h
    rw [F61.RankApi.IndepAux.prodX_coord, form_emV_off hb x h, emV_off x h]
    simp

/-- The vectors that vanish on the block: every element of `W` keeps this space. -/
def Off (ν : Fin n → B) (v : B →₀ ℝ) : Prop := ∀ i, v (ν i) = 0

theorem off_act (hb : Block M ν C) (w : W) : ∀ v, Off ν v →
    Off ν (CoxeterSystem.geometricRepresentation cs w v) := by
  refine cs.simple_induction_left (p := fun w => ∀ v, Off ν v →
    Off ν (CoxeterSystem.geometricRepresentation cs w v)) w ?_ ?_
  · intro v hv; simpa using hv
  · intro w b ih v hv i
    have h1 := ih v hv
    rw [map_mul, Module.End.mul_apply, HXBRGAux.grep_simple, HXBRGAux.refl_apply, Finsupp.sub_apply, h1 i,
      Finsupp.smul_apply]
    by_cases h : b ∈ Set.range ν
    · obtain ⟨j, rfl⟩ := h
      have h0 : CoxeterMatrix.geometricForm M (Finsupp.single (ν j) 1)
          (CoxeterSystem.geometricRepresentation cs w v) = 0 := by
        rw [HXBRGAux.form_single, Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hr : b ∈ Set.range ν
        · obtain ⟨k, rfl⟩ := hr; rw [h1 k, zero_smul]
        · rw [M.symmetric, hb.off b hr j]; simp [Real.cos_pi_div_two]
      rw [h0]; simp
    · rw [Finsupp.single_apply, ite_eq_right (fun e => h ⟨i, e.symm⟩)]; simp

end Block

section A3data

inductive L
  | n1 | n2 | n3 | p1 | p2 | p3 | p12 | p23 | p123
  deriving DecidableEq

instance : Fintype L :=
  ⟨{.n1, .n2, .n3, .p1, .p2, .p3, .p12, .p23, .p123}, fun l => by cases l <;> decide⟩

def CA3 : Fin 3 → Fin 3 → ℚ := ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]

def colA3 : Fin 3 → Bool := ![true, false, true]

/-- The label as a vector in simple root coordinates. -/
def labQ : L → Fin 3 → ℚ
  | .n1 => ![-1, 0, 0] | .n2 => ![0, -1, 0] | .n3 => ![0, 0, -1]
  | .p1 => ![1, 0, 0] | .p2 => ![0, 1, 0] | .p3 => ![0, 0, 1]
  | .p12 => ![1, 1, 0] | .p23 => ![0, 1, 1] | .p123 => ![1, 1, 1]

/-- The four points `e_0, ..., e_3` (centred basis vectors) in simple root coordinates. -/
def eQ : Fin 4 → Fin 3 → ℚ :=
  ![![3/4, 1/2, 1/4], ![-1/4, 1/2, 1/4], ![-1/4, -1/2, 1/4], ![-1/4, -1/2, -3/4]]

/-- The point `x_a` of the label, moved by `π`. -/
def xP (π : Fin 4 → Fin 4) : L → Fin 3 → ℚ
  | .n1 => -eQ (π 0) | .n2 => eQ (π 0) + eQ (π 2) | .n3 => eQ (π 3)
  | .p1 => eQ (π 0) | .p2 => eQ (π 1) + eQ (π 3) | .p3 => -eQ (π 3)
  | .p12 => -eQ (π 2) | .p23 => eQ (π 1) | .p123 => eQ (π 0) + eQ (π 1)

/-- The point `c_w x_{SR a}` of the label, moved by `π`. -/
def zP (π : Fin 4 → Fin 4) : L → Fin 3 → ℚ
  | .n1 => -eQ (π 0) | .n2 => eQ (π 2) + eQ (π 3) | .n3 => eQ (π 3)
  | .p1 => -eQ (π 1) | .p2 => eQ (π 0) + eQ (π 1) | .p3 => eQ (π 2)
  | .p12 => eQ (π 0) | .p23 => -eQ (π 3) | .p123 => eQ (π 0) + eQ (π 2)

def rL : L → L
  | .n1 => .p1 | .n2 => .p123 | .n3 => .p3 | .p1 => .p23 | .p2 => .n2 | .p3 => .p12
  | .p12 => .n1 | .p23 => .n3 | .p123 => .p2

def sL : L → L
  | .n1 => .p1 | .n2 => .n2 | .n3 => .p3 | .p1 => .n1 | .p2 => .p123 | .p3 => .n3
  | .p12 => .p23 | .p23 => .p12 | .p123 => .p2

def fL (l : L) : L := sL (rL l)

/-- The rational form of the library's `R` on labels, for a block. -/
def RQ {n : ℕ} (C : Fin n → Fin n → ℚ) (col : Fin n → Bool) (x : Fin n → ℚ) : Fin n → ℚ :=
  if ∃ i, col i = false ∧ x = Pi.single i 1 then -x
  else if ∃ i, col i = true ∧ x = -Pi.single i 1 then -x
  else prodQ C col true (prodQ C col false x)

/-- The rational form of the library's `S` on labels, for a block. -/
def SQ {n : ℕ} (C : Fin n → Fin n → ℚ) (col : Fin n → Bool) (x : Fin n → ℚ) : Fin n → ℚ :=
  if ∃ i, col i = false ∧ x = -Pi.single i 1 then x
  else if ∃ i, col i = true ∧ (x = Pi.single i 1 ∨ x = -Pi.single i 1) then -x
  else prodQ C col true x

theorem RQ_lab : ∀ l, RQ CA3 colA3 (labQ l) = labQ (rL l) := by decide +kernel
theorem SQ_lab : ∀ l, SQ CA3 colA3 (labQ l) = labQ (sL l) := by decide +kernel
theorem labQ_inj : ∀ l m, labQ l = labQ m → l = m := by decide +kernel
theorem labQ_ne : ∀ l, ∃ i, labQ l i ≠ 0 := by decide +kernel
theorem eQ_inj : ∀ i j, eQ i = eQ j → i = j := by decide +kernel
theorem xQ_eq : ∀ l, xP id l - prodQ CA3 colA3 true (prodQ CA3 colA3 false (xP id l)) = labQ l := by decide +kernel
theorem zQ_eq : ∀ l, prodQ CA3 colA3 false (xP id (fL l)) = zP id l := by decide +kernel
theorem reflQ_eQ : ∀ i : Fin 3, ∀ k, reflQ CA3 i (eQ k) = eQ (Equiv.swap i.castSucc i.succ k) := by decide +kernel
theorem single_eQ : ∀ i : Fin 3, (Pi.single i 1 : Fin 3 → ℚ) = eQ i.castSucc - eQ i.succ := by decide +kernel
theorem pos_lab : ∀ i j : Fin 4, i ≠ j → (∀ k, 0 ≤ (eQ i - eQ j) k) → ∃ l, eQ i - eQ j = labQ l := by decide +kernel
theorem neg_lab : ∀ i : Fin 3, ∃ l, -Pi.single i 1 = labQ l := by decide +kernel
theorem lab_cases : ∀ l, (∃ i : Fin 3, labQ l = -Pi.single i 1) ∨
    ∃ i j : Fin 4, i ≠ j ∧ labQ l = eQ i - eQ j ∧ ∀ k, 0 ≤ labQ l k := by decide +kernel
theorem two_points : ∀ a b i j : Fin 4, a ≠ b → i ≠ j → ∃ τ : Equiv.Perm (Fin 4), τ a = i ∧ τ b = j := by
  decide +kernel
theorem c_eQ : ∀ k, prodQ CA3 colA3 true (prodQ CA3 colA3 false (eQ k)) = eQ (![1, 3, 0, 2] k) := by decide +kernel

/-- Two labels are compatible (as a finite test). -/
def compL (l m : L) : Prop :=
  ∃ k : Fin 6, ∃ i : Fin 3, labQ (rL^[k] l) = -Pi.single i 1 ∧ labQ (rL^[k] m) i = 0

instance (l m : L) : Decidable (compL l m) := by unfold compL; infer_instance

theorem rL_six : ∀ l, rL^[6] l = l := by decide +kernel

/-- The level test: the label lies in level `i` (period 6). -/
def levL (l : L) (i : ℕ) : Prop :=
  if i % 2 = 0 then rL^[i / 2] .n2 = l else rL^[i / 2] .p1 = l ∨ rL^[i / 2] .p3 = l

instance (l : L) (i : ℕ) : Decidable (levL l i) := by unfold levL; infer_instance

theorem rL_period (k : ℕ) (l : L) : rL^[k + 6] l = rL^[k] l := by
  rw [Function.iterate_add_apply, rL_six]

theorem levL_period (l : L) (i : ℕ) : levL l (i + 12) ↔ levL l i := by
  unfold levL
  have h1 : (i + 12) % 2 = i % 2 := by omega
  have h2 : (i + 12) / 2 = i / 2 + 6 := by omega
  rw [h1, h2]
  simp only [rL_period]

theorem levL_block (l : L) {G : Type} [Group G] (t : G) (ht : t * t = 1) :
    ((List.range 12).map (fun i => if levL l i then t else 1)).prod = 1 := by
  have h : ∀ (l : L), (((List.range 12).map (fun i => decide (levL l i))).count true) % 2 = 0 := by decide +kernel
  have hc := h l
  generalize hb : (List.range 12).map (fun i => decide (levL l i)) = b at hc
  have key : ∀ b : List Bool, (b.map (fun x => if x = true then t else 1)).prod = t ^ (b.count true) := by
    intro b
    induction b with
    | nil => simp
    | cons a b ih => cases a <;> simp [ih, pow_succ']
  have e : (List.range 12).map (fun i => if levL l i then t else 1) = b.map (fun x => if x = true then t else 1) := by
    rw [← hb, List.map_map]
    apply List.map_congr_left
    intro i _
    simp
  rw [e, key]
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hc
  rw [hm, pow_mul, pow_two, ht, one_pow]

end A3data

/-! ### The library's label maps on a block -/

section BlockMaps

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {M : CoxeterMatrix B} {ν : Fin n → B} {C : Fin n → Fin n → ℚ}
variable {W : Type} [Group W] {cs : CoxeterSystem M W}

theorem emV_eq_simple (hb : Block M ν C) (x : Fin n → ℚ) (b : B) :
    emV ν x = simpleRoot b ↔ ∃ i, ν i = b ∧ x = Pi.single i 1 := by
  constructor
  · intro h
    have hr : b ∈ Set.range ν := by
      by_contra hr
      have := congrArg (fun v : B →₀ ℝ => v b) h
      simp [emV_off x hr, simpleRoot] at this
    obtain ⟨i, rfl⟩ := hr
    exact ⟨i, rfl, emV_inj hb (h.trans (emV_single i).symm)⟩
  · rintro ⟨i, rfl, rfl⟩; exact emV_single i

theorem emV_eq_neg_simple (hb : Block M ν C) (x : Fin n → ℚ) (b : B) :
    emV ν x = -simpleRoot b ↔ ∃ i, ν i = b ∧ x = -Pi.single i 1 := by
  rw [← neg_eq_iff_eq_neg, ← emV_neg, emV_eq_simple hb]
  simp only [neg_eq_iff_eq_neg]

theorem Rphi_emV (hb : Block M ν C) (χ : Bicolouring cs) {col : Fin n → Bool} (hc : ∀ i, χ.colour (ν i) = col i)
    (x : Fin n → ℚ) : Rphi χ (emV ν x) = emV ν (RQ C col x) := by
  classical
  have h1 : (∃ i, χ.colour i = false ∧ emV ν x = simpleRoot i) ↔ ∃ i, col i = false ∧ x = Pi.single i 1 := by
    simp only [emV_eq_simple hb]
    constructor
    · rintro ⟨_, h, i, rfl, h'⟩; exact ⟨i, (hc i).symm.trans h, h'⟩
    · rintro ⟨i, h, h'⟩; exact ⟨_, (hc i).trans h, i, rfl, h'⟩
  have h2 : (∃ i, χ.colour i = true ∧ emV ν x = -simpleRoot i) ↔ ∃ i, col i = true ∧ x = -Pi.single i 1 := by
    simp only [emV_eq_neg_simple hb]
    constructor
    · rintro ⟨_, h, i, rfl, h'⟩; exact ⟨i, (hc i).symm.trans h, h'⟩
    · rintro ⟨i, h, h'⟩; exact ⟨_, (hc i).trans h, i, rfl, h'⟩
  unfold Rphi RQ
  simp only [h1, h2]
  split_ifs
  · rw [emV_neg]
  · rw [emV_neg]
  · rw [map_mul, Module.End.mul_apply, prod_emV cs hb χ hc, prod_emV cs hb χ hc]

theorem Sphi_emV (hb : Block M ν C) (χ : Bicolouring cs) {col : Fin n → Bool} (hc : ∀ i, χ.colour (ν i) = col i)
    (x : Fin n → ℚ) : Sphi χ (emV ν x) = emV ν (SQ C col x) := by
  classical
  have h1 : (∃ i, χ.colour i = false ∧ emV ν x = -simpleRoot i) ↔ ∃ i, col i = false ∧ x = -Pi.single i 1 := by
    simp only [emV_eq_neg_simple hb]
    constructor
    · rintro ⟨_, h, i, rfl, h'⟩; exact ⟨i, (hc i).symm.trans h, h'⟩
    · rintro ⟨i, h, h'⟩; exact ⟨_, (hc i).trans h, i, rfl, h'⟩
  have h2 : (∃ i, χ.colour i = true ∧ (emV ν x = simpleRoot i ∨ emV ν x = -simpleRoot i)) ↔
      ∃ i, col i = true ∧ (x = Pi.single i 1 ∨ x = -Pi.single i 1) := by
    simp only [emV_eq_neg_simple hb, emV_eq_simple hb]
    constructor
    · rintro ⟨_, h, ⟨i, rfl, h'⟩ | ⟨i, rfl, h'⟩⟩
      · exact ⟨i, (hc i).symm.trans h, Or.inl h'⟩
      · exact ⟨i, (hc i).symm.trans h, Or.inr h'⟩
    · rintro ⟨i, h, h' | h'⟩
      · exact ⟨_, (hc i).trans h, Or.inl ⟨i, rfl, h'⟩⟩
      · exact ⟨_, (hc i).trans h, Or.inr ⟨i, rfl, h'⟩⟩
  unfold Sphi SQ
  simp only [h1, h2]
  split_ifs
  · rfl
  · rw [emV_neg]
  · rw [prod_emV cs hb χ hc]

theorem Off.neg {v : B →₀ ℝ} (h : Off ν v) : Off ν (-v) := fun i => by simp [h i]

theorem off_simple {b : B} (h : b ∉ Set.range ν) : Off ν (simpleRoot b) := fun i => by
  rw [simpleRoot, Finsupp.single_apply, ite_eq_right (fun e => h ⟨i, e.symm⟩)]

theorem off_Rphi (hb : Block M ν C) (χ : Bicolouring cs) {v : B →₀ ℝ} (h : Off ν v) : Off ν (Rphi χ v) := by
  classical
  unfold Rphi
  split_ifs
  · exact h.neg
  · exact h.neg
  · exact off_act cs hb _ v h

theorem off_Sphi (hb : Block M ν C) (χ : Bicolouring cs) {v : B →₀ ℝ} (h : Off ν v) : Off ν (Sphi χ v) := by
  classical
  unfold Sphi
  split_ifs
  · exact h
  · exact h.neg
  · exact off_act cs hb _ v h

end BlockMaps

section A3maps

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {ν : Fin 3 → B}
variable {W : Type} [Group W] {cs : CoxeterSystem M W}

theorem Rphi_lab (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (l : L) :
    Rphi χ (emV ν (labQ l)) = emV ν (labQ (rL l)) := by rw [Rphi_emV hb χ hc, RQ_lab]

theorem Sphi_lab (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (l : L) :
    Sphi χ (emV ν (labQ l)) = emV ν (labQ (sL l)) := by rw [Sphi_emV hb χ hc, SQ_lab]

theorem Rphi_iter_lab (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (k : ℕ) (l : L) :
    (Rphi χ)^[k] (emV ν (labQ l)) = emV ν (labQ (rL^[k] l)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Rphi_lab hb χ hc]

theorem rL_mod (k : ℕ) (l : L) : rL^[k] l = rL^[k % 6] l := by
  conv_lhs => rw [← Nat.mod_add_div k 6]
  generalize k / 6 = q
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, rL_period, ih]

theorem compat_lab (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (l m : L) :
    Compat χ (emV ν (labQ l)) (emV ν (labQ m)) ↔ compL l m := by
  constructor
  · rintro ⟨k, b, h1, h2⟩
    rw [Rphi_iter_lab hb χ hc] at h1 h2
    obtain ⟨i, rfl, h⟩ := (emV_eq_neg_simple hb _ _).1 h1
    rw [emV_on hb] at h2
    refine ⟨⟨k % 6, Nat.mod_lt _ (by norm_num)⟩, i, ?_, ?_⟩
    · rw [← rL_mod]; exact h
    · rw [← rL_mod]; exact_mod_cast h2
  · rintro ⟨k, i, h1, h2⟩
    refine ⟨k, ν i, ?_, ?_⟩
    · rw [Rphi_iter_lab hb χ hc]; exact (emV_eq_neg_simple hb _ _).2 ⟨i, rfl, h1⟩
    · rw [Rphi_iter_lab hb χ hc, emV_on hb, h2]; simp

theorem xv_lab [Finite W] (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (l : L) :
    xv χ (emV ν (labQ l)) = emV ν (xP id l) := by
  apply (F16.one_sub_cox_bijective cs χ).1.1
  rw [LinearMap.sub_apply, LinearMap.id_apply, (F16.one_sub_cox_bijective cs χ).2, LinearMap.sub_apply,
    LinearMap.id_apply, map_mul, Module.End.mul_apply, prod_emV cs hb χ hc, prod_emV cs hb χ hc, ← emV_sub, xQ_eq]

/-- Every element of `W` permutes the four points. -/
theorem exists_perm (hb : Block M ν CA3) (w : W) : ∃ π : Equiv.Perm (Fin 4), ∀ i,
    CoxeterSystem.geometricRepresentation cs w (emV ν (eQ i)) = emV ν (eQ (π i)) := by
  refine cs.simple_induction_left (p := fun w => ∃ π : Equiv.Perm (Fin 4), ∀ i,
    CoxeterSystem.geometricRepresentation cs w (emV ν (eQ i)) = emV ν (eQ (π i))) w ?_ ?_
  · exact ⟨1, fun i => by simp⟩
  · rintro w b ⟨π, h⟩
    by_cases hr : b ∈ Set.range ν
    · obtain ⟨i, rfl⟩ := hr
      refine ⟨Equiv.swap i.castSucc i.succ * π, fun k => ?_⟩
      rw [map_mul, Module.End.mul_apply, h, simple_emV_on cs hb, reflQ_eQ]; rfl
    · refine ⟨π, fun k => ?_⟩
      rw [map_mul, Module.End.mul_apply, h, simple_emV_off cs hb _ hr]

/-- The permutation of the four points that `w` gives. -/
noncomputable def pm (hb : Block M ν CA3) (cs : CoxeterSystem M W) (w : W) : Equiv.Perm (Fin 4) :=
  (exists_perm (cs := cs) hb w).choose

theorem pm_spec (hb : Block M ν CA3) (w : W) (i : Fin 4) :
    CoxeterSystem.geometricRepresentation cs w (emV ν (eQ i)) = emV ν (eQ (pm hb cs w i)) :=
  (exists_perm (cs := cs) hb w).choose_spec i

theorem act_xP (hb : Block M ν CA3) (w : W) (l : L) (π : Fin 4 → Fin 4) :
    CoxeterSystem.geometricRepresentation cs w (emV ν (xP π l)) = emV ν (xP (pm hb cs w ∘ π) l) := by
  cases l <;> simp [xP, emV_neg, emV_add, map_neg, map_add, pm_spec hb]

theorem act_zP (hb : Block M ν CA3) (w : W) (l : L) (π : Fin 4 → Fin 4) :
    CoxeterSystem.geometricRepresentation cs w (emV ν (zP π l)) = emV ν (zP (pm hb cs w ∘ π) l) := by
  cases l <;> simp [zP, emV_neg, emV_add, map_neg, map_add, pm_spec hb]

theorem pm_unique (hb : Block M ν CA3) (w : W) (π : Equiv.Perm (Fin 4))
    (h : ∀ i, CoxeterSystem.geometricRepresentation cs w (emV ν (eQ i)) = emV ν (eQ (π i))) : pm hb cs w = π := by
  ext i
  have := (pm_spec (cs := cs) hb w i).symm.trans (h i)
  rw [eQ_inj _ _ (emV_inj hb this)]

theorem exists_lift (hb : Block M ν CA3) (τ : Equiv.Perm (Fin 4)) :
    ∃ w ∈ Subgroup.closure (Set.range fun i => cs.simple (ν i)), pm hb cs w = τ := by
  have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hτ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨cs.simple (ν i), Subgroup.subset_closure ⟨i, rfl⟩, pm_unique hb _ _ fun k => by
      rw [simple_emV_on cs hb, reflQ_eQ]⟩
  | one => exact ⟨1, Subgroup.one_mem _, pm_unique hb _ _ fun k => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨u * v, Subgroup.mul_mem _ hu hv, pm_unique hb _ _ fun k => by
      rw [map_mul, Module.End.mul_apply, pm_spec hb, pm_spec hb]; rfl⟩

theorem lab_mem_lev (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (l : L) (i : ℕ) :
    emV ν (labQ l) ∈ lev χ i ↔ levL l i := by
  have hoff : ∀ (k : ℕ) (v : B →₀ ℝ), Off ν v → (Rphi χ)^[k] v ≠ emV ν (labQ l) := by
    intro k v hv he
    have h1 : Off ν ((Rphi χ)^[k] v) := by
      clear he
      induction k with
      | zero => exact hv
      | succ k ih => rw [Function.iterate_succ_apply']; exact off_Rphi hb χ ih
    obtain ⟨i, hi⟩ := labQ_ne l
    have h2 := h1 i
    rw [he, emV_on hb] at h2
    exact hi (by exact_mod_cast h2)
  have hn2 : -simpleRoot (ν 1) = emV ν (labQ .n2) := by
    rw [← emV_single, ← emV_neg]; congr 1; decide +kernel
  have hp1 : simpleRoot (ν 0) = emV ν (labQ .p1) := by
    rw [← emV_single]; congr 1; decide +kernel
  have hp3 : simpleRoot (ν 2) = emV ν (labQ .p3) := by
    rw [← emV_single]; congr 1; decide +kernel
  have hinj : ∀ l m, emV ν (labQ l) = emV ν (labQ m) ↔ l = m :=
    fun l m => ⟨fun h => labQ_inj _ _ (emV_inj hb h), fun h => by rw [h]⟩
  have c0 : χ.colour (ν 0) = true := hc 0
  have c1 : χ.colour (ν 1) = false := hc 1
  have c2 : χ.colour (ν 2) = true := hc 2
  unfold lev levL
  split_ifs with hi
  · constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, he⟩
      by_cases hr : j ∈ Set.range ν
      · obtain ⟨k, rfl⟩ := hr
        fin_cases k
        · exact absurd (c0.symm.trans hj) (by simp)
        · change (Rphi χ)^[i / 2] (-simpleRoot (ν 1)) = _ at he
          rw [hn2, Rphi_iter_lab hb χ hc] at he
          exact (hinj _ _).1 he
        · exact absurd (c2.symm.trans hj) (by simp)
      · exact absurd he (hoff _ _ (off_simple hr).neg)
    · intro h
      exact ⟨_, ⟨ν 1, c1, rfl⟩, by rw [hn2, Rphi_iter_lab hb χ hc, h]⟩
  · constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, he⟩
      by_cases hr : j ∈ Set.range ν
      · obtain ⟨k, rfl⟩ := hr
        fin_cases k
        · change (Rphi χ)^[i / 2] (simpleRoot (ν 0)) = _ at he
          rw [hp1, Rphi_iter_lab hb χ hc] at he
          exact Or.inl ((hinj _ _).1 he)
        · exact absurd (c1.symm.trans hj) (by simp)
        · change (Rphi χ)^[i / 2] (simpleRoot (ν 2)) = _ at he
          rw [hp3, Rphi_iter_lab hb χ hc] at he
          exact Or.inr ((hinj _ _).1 he)
      · exact absurd he (hoff _ _ (off_simple hr))
    · rintro (h | h)
      · exact ⟨_, ⟨ν 0, c0, rfl⟩, by rw [hp1, Rphi_iter_lab hb χ hc, h]⟩
      · exact ⟨_, ⟨ν 2, c2, rfl⟩, by rw [hp3, Rphi_iter_lab hb χ hc, h]⟩

theorem lab_mem_aPos [Finite W] (hb : Block M ν CA3) (l : L) : emV ν (labQ l) ∈ aPos cs := by
  rw [HXBRGAux.mem_aPos']
  rcases lab_cases l with ⟨i, h⟩ | ⟨i, j, hij, h, hn⟩
  · exact Or.inr ⟨ν i, by rw [h, emV_neg, emV_single]⟩
  · left
    obtain ⟨τ, h0, h1⟩ := two_points 0 1 i j (by decide) hij
    obtain ⟨w, -, hw⟩ := exists_lift (cs := cs) hb τ
    refine ⟨w, ν 0, ?_, ?_⟩
    · rw [← emV_single, single_eQ, emV_sub, map_sub, pm_spec hb, pm_spec hb, hw, h, emV_sub, ← h0, ← h1]; rfl
    · intro b
      by_cases hr : b ∈ Set.range ν
      · obtain ⟨k, rfl⟩ := hr
        rw [emV_on hb]; exact_mod_cast hn k
      · rw [emV_off _ hr]

/-- Every almost positive root is a label of the block or vanishes on the block. -/
theorem aPos_dich [Finite W] (hb : Block M ν CA3) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    (∃ l, a = emV ν (labQ l)) ∨ Off ν a := by
  rw [HXBRGAux.mem_aPos'] at ha
  rcases ha with ⟨w, b, h, hn⟩ | ⟨b, rfl⟩
  · by_cases hr : b ∈ Set.range ν
    · obtain ⟨i, rfl⟩ := hr
      left
      rw [← emV_single, single_eQ, emV_sub, map_sub, pm_spec hb, pm_spec hb, ← emV_sub] at h
      obtain ⟨l, hl⟩ := pos_lab (pm hb cs w i.castSucc) (pm hb cs w i.succ)
        (fun e => absurd ((pm hb cs w).injective e) (Fin.castSucc_lt_succ).ne) (fun k => by
          have := hn (ν k)
          rw [← h, emV_on hb] at this
          exact_mod_cast this)
      exact ⟨l, by rw [← h, hl]⟩
    · right; rw [← h]; exact off_act cs hb w _ (off_simple hr)
  · by_cases hr : b ∈ Set.range ν
    · obtain ⟨i, rfl⟩ := hr
      obtain ⟨l, hl⟩ := neg_lab i
      exact Or.inl ⟨l, by rw [← hl, emV_neg, emV_single]⟩
    · exact Or.inr (off_simple hr).neg

/-- Every almost positive root is a root. -/
theorem aPos_root [Finite W] {a : B →₀ ℝ} (ha : a ∈ aPos cs) : a ∈ roots cs := by
  rw [HXBRGAux.mem_aPos'] at ha
  rcases ha with ⟨w, i, h, _⟩ | ⟨i, rfl⟩
  · exact ⟨w, i, h⟩
  · refine ⟨cs.simple i, i, ?_⟩
    rw [HXBRGAux.grep_simple, HXBRGAux.refl_apply, F16.simpleRoot, HXBRGAux.form_single,
      Finsupp.linearCombination_single]
    ext b
    by_cases h : i = b
    · simp [h, Real.cos_pi]; norm_num
    · simp [h, Real.cos_pi]

/-- When 12 divides the number of levels, the factor `κ` of a label of the block is `1`. -/
theorem kappa_lab [Finite W] (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (h12 : 12 ∣ χ.order) (l : L) : kappa χ (emV ν (labQ l)) = 1 := by
  classical
  obtain ⟨q, hq⟩ := h12
  have ht : rootRefl cs (emV ν (labQ l)) * rootRefl cs (emV ν (labQ l)) = 1 := by
    obtain ⟨w0, i0, hw0⟩ := aPos_root (cs := cs) (lab_mem_aPos (cs := cs) hb l)
    have hre : IsRootReflection cs (emV ν (labQ l)) (rootRefl cs (emV ν (labQ l))) :=
      Classical.epsilon_spec ⟨_, w0, i0, hw0, rfl⟩
    obtain ⟨w, i, _, h⟩ := hre
    rw [h]
    simp [mul_assoc]
  have hf : lvlFactor χ (emV ν (labQ l)) = fun i => if levL l i then rootRefl cs (emV ν (labQ l)) else 1 := by
    funext i
    unfold lvlFactor
    simp only [lab_mem_lev hb χ hc]
  unfold kappa
  rw [hq, hf]
  clear hq hf
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm, List.range_add, List.map_append, List.prod_append, levL_block l _ ht, one_mul,
      List.map_map]
    refine (congrArg List.prod (List.map_congr_left fun i _ => ?_)).trans ih
    simp only [Function.comp_apply, Nat.add_comm 12 i, levL_period]

end A3maps

section Model

open L85NonsplitCore

/-- The sum of the points of a set. -/
def sQ (Z : Finset (Fin 4)) : Fin 3 → ℚ := ∑ i ∈ Z, eQ i

theorem sQ_inj : ∀ Z Z' : Finset (Fin 4), Z.card = 2 → Z'.card = 2 → sQ Z = sQ Z' → Z = Z' := by decide +kernel
theorem sQ_pair {i j : Fin 4} (h : i ≠ j) : sQ {i, j} = eQ i + eQ j := by
  unfold sQ; rw [Finset.sum_pair h]
theorem zP_eq : ∀ τ : Equiv.Perm (Fin 4), ∀ l, l ≠ .n2 → l ≠ .p2 → zP τ l = -xP τ (rL l) := by decide +kernel
theorem rL_lev0 : ∀ l, l ≠ .p2 → ¬ levL (rL l) 0 := by decide +kernel

/-- The five kinds of atoms at a position `τ`. -/
def std (τ : Fin 4 → Fin 4) : Fin 5 → Atom :=
  ![.A (τ 0), .C (τ 3), .I {τ 0, τ 1}, .P (τ 0) (τ 2), .Q (τ 1) (τ 3)]

/-- The labels of the five kinds. -/
def labs : Fin 5 → Finset L := ![{.n1}, {.n3}, {.p123}, {.p1, .p12}, {.p23, .p3}]

def Adj1b : Atom → Atom → Bool
  | .A i, .C j => decide (i ≠ j)
  | .P i j, .C l => decide (l ≠ i ∧ l ≠ j)
  | .Q i j, .A l => decide (l ≠ i ∧ l ≠ j)
  | .P i j, .I Z => decide (i ∈ Z ∧ j ∉ Z)
  | .Q i j, .I Z => decide (i ∈ Z ∧ j ∉ Z)
  | _, _ => false

theorem adj1b_iff (a b : Atom) : Adj1b a b = true ↔ Adj1 a b := by
  cases a <;> cases b <;> simp [Adj1b, Adj1]

theorem std_adj : ∀ τ : Equiv.Perm (Fin 4), ∀ k k', k ≠ k' → (∀ l ∈ labs k, ∀ m ∈ labs k', compL l m) →
    (Adj1b (std τ k) (std τ k') || Adj1b (std τ k') (std τ k)) = true := by decide +kernel
theorem labs_disj : ∀ k k' l, l ∈ labs k → l ∈ labs k' → k = k' := by decide +kernel
theorem labs_ne : ∀ k, ∃ l, l ∈ labs k := by decide +kernel
theorem not_comp_two : ¬ compL .n2 .p2 ∧ ¬ compL .p2 .n2 := by decide +kernel

end Model

section Atoms

open L85NonsplitCore

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {ν : Fin 3 → B}
variable {W : Type} [Group W] {cs : CoxeterSystem M W}

/-- The vertex `(l, x)` on the block. -/
noncomputable def vt (ν : Fin 3 → B) (l : L) (x : Fin 3 → ℚ) : CPFVtx B := ⟨emV ν (labQ l), emV ν x⟩

theorem lab_inj (hb : Block M ν CA3) {l m : L} (h : emV ν (labQ l) = emV ν (labQ m)) : l = m :=
  labQ_inj _ _ (emV_inj hb h)

theorem vt_inj (hb : Block M ν CA3) {l m : L} {x y : Fin 3 → ℚ} : vt ν l x = vt ν m y ↔ l = m ∧ x = y := by
  constructor
  · intro h
    exact ⟨lab_inj hb (congrArg CPFVtx.root h), emV_inj hb (congrArg CPFVtx.pt h)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The vertex has a label of the block. -/
def InA (ν : Fin 3 → B) (v : CPFVtx B) : Prop := ∃ l, v.root = emV ν (labQ l)

theorem not_inA_off (hb : Block M ν CA3) {v : CPFVtx B} (h : InA ν v) : ¬ Off ν v.root := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨i, hi⟩ := labQ_ne l
  intro ho
  have := ho i
  rw [hl, emV_on hb] at this
  exact hi (by exact_mod_cast this)

variable [Finite W]

theorem face_of_labels (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (τ : Equiv.Perm (Fin 4)) (f : Finset L) (hf : ∀ l ∈ f, ∀ m ∈ f, l ≠ m → compL l m) :
    f.image (fun l => vt ν l (xP τ l)) ∈ cpf cs χ := by
  classical
  obtain ⟨u, -, hu⟩ := exists_lift (cs := cs) hb τ
  rw [HXBRGAux.mem_cpf']
  refine ⟨f.image (fun l => emV ν (labQ l)), (HXBRGAux.mem_gammaC' _ _).2 ⟨?_, ?_⟩, u, ?_⟩
  · exact Finset.image_subset_iff.2 fun l _ => lab_mem_aPos hb l
  · intro a ha b hb' hab
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hb'
    exact (compat_lab hb χ hc l m).2 (hf l hl m hm fun e => hab (by rw [e]))
  · rw [Finset.image_image]
    refine Finset.image_congr fun l _ => ?_
    simp only [Function.comp_apply, vt, CPFVtx.mk.injEq, true_and]
    rw [xv_lab hb χ hc, act_xP hb, hu]; rfl

theorem single_face (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (τ : Equiv.Perm (Fin 4)) (l : L) : {vt ν l (xP τ l)} ∈ cpf cs χ := by
  have := face_of_labels hb χ hc τ {l} (by
    intro a ha b hb' hab
    rw [Finset.mem_singleton] at ha hb'
    exact absurd (ha.trans hb'.symm) hab)
  simpa using this

/-- What a face of `CPF(W)` looks like on the block. -/
theorem face_labels (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) :
    ∃ τ : Equiv.Perm (Fin 4), (∀ v ∈ s, ∀ l, v.root = emV ν (labQ l) → v = vt ν l (xP τ l)) ∧
      ∀ v ∈ s, ∀ v' ∈ s, ∀ l m, v.root = emV ν (labQ l) → v'.root = emV ν (labQ m) → l ≠ m → compL l m := by
  classical
  obtain ⟨f, hf, u, rfl⟩ := (HXBRGAux.mem_cpf' _ _).1 hs
  obtain ⟨-, hcm⟩ := (HXBRGAux.mem_gammaC' _ _).1 hf
  refine ⟨pm hb cs u, ?_, ?_⟩
  · intro v hv l hl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
    simp only at hl
    subst hl
    simp only [vt, CPFVtx.mk.injEq, true_and]
    rw [xv_lab hb χ hc, act_xP hb]; rfl
  · intro v hv v' hv' l m hl hm hlm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hv'
    simp only at hl hm
    subst hl hm
    exact (compat_lab hb χ hc l m).1 (hcm _ ha _ ha' fun e => hlm (lab_inj hb e))

theorem face_dich (hb : Block M ν CA3) (χ : Bicolouring cs) {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ)
    {v : CPFVtx B} (hv : v ∈ s) : InA ν v ∨ Off ν v.root :=
  aPos_dich hb (HXBRGAux.root_mem_aPos_of_mem χ hs hv)

/-- The union of a face on the block and a face off the block is a face. -/
theorem face_union (hb : Block M ν CA3) (χ : Bicolouring cs) {s t : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) (ht : t ∈ cpf cs χ) (hsA : ∀ v ∈ s, InA ν v) (htO : ∀ v ∈ t, Off ν v.root) :
    s ∪ t ∈ cpf cs χ := by
  classical
  obtain ⟨p, hpp⟩ : ∃ p : B → Prop, ∀ b, p b ↔ b ∈ Set.range ν := ⟨_, fun _ => Iff.rfl⟩
  have hp : HXBRGAux.Split (M := M) (p := p) := by
    intro b b' hpb hb'
    obtain ⟨i, rfl⟩ := (hpp b).1 hpb
    rw [M.symmetric]; exact hb.off b' (fun h => hb' ((hpp b').2 h)) i
  haveI := HXBRGAux.finite_restr cs hp
  haveI := HXBRGAux.finite_restr cs hp.neg
  have hAo : ∀ x : CPFVtx {b // p b}, Off ν (HXBRGAux.PhiV p x).root → HXBRGAux.emb p x.root = 0 := by
    intro x h
    ext b
    by_cases hr : p b
    · obtain ⟨i, rfl⟩ := (hpp b).1 hr; exact h i
    · exact HXBRGAux.emb_apply_not _ hr
  have hOo : ∀ y : CPFVtx {b // ¬ p b}, Off ν (HXBRGAux.PhiV (fun b => ¬ p b) y).root := by
    intro y i
    exact HXBRGAux.emb_apply_not (p := fun b => ¬ p b) _ (not_not.2 ((hpp _).2 ⟨i, rfl⟩))
  rw [HXBRGAux.cpf_split cs hp χ] at hs ht ⊢
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨sC, hsC, sD, hsD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hS
  obtain ⟨tC, htC, tD, htD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hT
  rw [HXBRGAux.image_joinFace] at hsA htO ⊢
  rw [HXBRGAux.image_joinFace]
  have h1 : sD = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
    not_inA_off hb (hsA _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))) (hOo y)
  have h2 : tC = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    have h0 := hAo x (htO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    exact (map_ne_zero_iff _ HXBRGAux.emb_injective).2
      (HXBRGAux.aPos_ne_zero _ (HXBRGAux.root_mem_aPos_of_mem _ htC hx)) h0
  subst h1 h2
  refine Finset.mem_image.2 ⟨_, (HXREDJAux.mem_jn _ _ _).2 ⟨sC, hsC, tD, htD, rfl⟩, ?_⟩
  rw [HXBRGAux.image_joinFace]
  simp

/-! The vertex map `T = S ∘ R_ρ ∘ w`. -/

variable (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) (ρ : CPFVtx B → W) (w : W)

/-- The vertex map. -/
noncomputable def Tm (χ : Bicolouring cs) (ρ : CPFVtx B → W) (w : W) (v : CPFVtx B) : CPFVtx B :=
  Sx χ (Rrho χ ρ (act cs w v))

include hb hc in
theorem Tm_root {v : CPFVtx B} {l : L} (h : v.root = emV ν (labQ l)) :
    (Tm χ ρ w v).root = emV ν (labQ (fL l)) := by
  change Sphi χ (Rphi χ v.root) = _
  rw [h, Rphi_lab hb χ hc, Sphi_lab hb χ hc]; rfl

include hb in
theorem Tm_off {v : CPFVtx B} (h : Off ν v.root) : Off ν (Tm χ ρ w v).root :=
  off_Sphi hb χ (off_Rphi hb χ h)

include hb hc in
theorem rho_lab (hρ : IsUChoice χ ρ) (τ : Equiv.Perm (Fin 4)) (l : L) :
    xP (pm hb cs (ρ (vt ν l (xP τ l)))) l = xP τ l := by
  have h := hρ _ (single_face hb χ hc τ l)
  change CoxeterSystem.geometricRepresentation cs _ (xv χ (emV ν (labQ l))) = emV ν (xP τ l) at h
  rw [xv_lab hb χ hc, act_xP hb] at h
  exact emV_inj hb h

include hb hc in
/-- The vertex map on the block. -/
theorem Tm_lab (h12 : 12 ∣ χ.order) (τ : Equiv.Perm (Fin 4)) {l : L} (h1 : l ≠ .n2) (h2 : l ≠ .p2) :
    Tm χ ρ w (vt ν l (xP τ l)) =
      vt ν (fL l) (zP (pm hb cs (ρ (vt ν l (xP (pm hb cs w ∘ τ) l)))) l) := by
  have e1 : act cs w (vt ν l (xP τ l)) = vt ν l (xP (pm hb cs w ∘ τ) l) := by
    simp only [act, vt, act_xP hb]
  unfold Tm
  rw [e1]
  set u := ρ (vt ν l (xP (pm hb cs w ∘ τ) l)) with hu
  have e2 : Rrho χ ρ (vt ν l (xP (pm hb cs w ∘ τ) l)) =
      ⟨emV ν (labQ (rL l)), emV ν (xP (pm hb cs u) (rL l))⟩ := by
    unfold Rrho
    rw [← hu]
    simp only [vt]
    rw [Rphi_lab hb χ hc, kappa_lab hb χ hc h12, mul_one, xv_lab hb χ hc, act_xP hb]; rfl
  rw [e2]
  unfold Sx
  simp only
  set g := chooseU χ (emV ν (labQ (rL l))) (emV ν (xP (pm hb cs u) (rL l))) with hg
  have hgs : CoxeterSystem.geometricRepresentation cs g (xv χ (emV ν (labQ (rL l)))) =
      emV ν (xP (pm hb cs u) (rL l)) :=
    Classical.epsilon_spec (p := fun g : W => CoxeterSystem.geometricRepresentation cs g
      (xv χ (emV ν (labQ (rL l)))) = emV ν (xP (pm hb cs u) (rL l)))
      ⟨u, by rw [xv_lab hb χ hc, act_xP hb]; rfl⟩
  rw [xv_lab hb χ hc, act_xP hb] at hgs
  have hgs' : xP (pm hb cs g) (rL l) = xP (pm hb cs u) (rL l) := emV_inj hb hgs
  have hl : lam χ (emV ν (labQ (rL l))) = χ.prod false := by
    unfold lam lvlFactor
    rw [ite_eq_right (fun h => rL_lev0 l h2 ((lab_mem_lev hb χ hc _ _).1 h)), one_mul]
  rw [hl, Sphi_lab hb χ hc, xv_lab hb χ hc, map_mul, Module.End.mul_apply, prod_emV cs hb χ hc]
  have e3 : prodQ CA3 colA3 false (xP id (sL (rL l))) = zP id l := zQ_eq l
  rw [e3, act_zP hb]
  change (⟨_, emV ν (zP (pm hb cs g) l)⟩ : CPFVtx B) = _
  rw [zP_eq _ l h1 h2, hgs', ← zP_eq _ l h1 h2]; rfl

/-- The choice of the four-point model that a `u`-choice gives. -/
noncomputable def cOf (hb : Block M ν CA3) (cs : CoxeterSystem M W) (ρ : CPFVtx B → W) : Choice where
  h Z := {pm hb cs (ρ (vt ν .p123 (sQ Z))) 0, pm hb cs (ρ (vt ν .p123 (sQ Z))) 2}
  fP k := pm hb cs (ρ (vt ν .p1 (eQ k))) 1
  gP k := pm hb cs (ρ (vt ν .p12 (-eQ k))) 0
  fQ k := pm hb cs (ρ (vt ν .p23 (eQ k))) 3
  gQ k := pm hb cs (ρ (vt ν .p3 (-eQ k))) 2

theorem exists_at (a i : Fin 4) : ∃ τ : Equiv.Perm (Fin 4), τ a = i := ⟨Equiv.swap a i, Equiv.swap_apply_left a i⟩

include hc in
theorem rho_p1 (hρ : IsUChoice χ ρ) (k : Fin 4) : pm hb cs (ρ (vt ν .p1 (eQ k))) 0 = k := by
  obtain ⟨τ, rfl⟩ := exists_at 0 k
  exact eQ_inj _ _ (rho_lab hb χ hc ρ hρ τ .p1)

include hc in
theorem rho_p23 (hρ : IsUChoice χ ρ) (k : Fin 4) : pm hb cs (ρ (vt ν .p23 (eQ k))) 1 = k := by
  obtain ⟨τ, rfl⟩ := exists_at 1 k
  exact eQ_inj _ _ (rho_lab hb χ hc ρ hρ τ .p23)

include hc in
theorem rho_p12 (hρ : IsUChoice χ ρ) (k : Fin 4) : pm hb cs (ρ (vt ν .p12 (-eQ k))) 2 = k := by
  obtain ⟨τ, rfl⟩ := exists_at 2 k
  exact eQ_inj _ _ (neg_injective (rho_lab hb χ hc ρ hρ τ .p12))

include hc in
theorem rho_p3 (hρ : IsUChoice χ ρ) (k : Fin 4) : pm hb cs (ρ (vt ν .p3 (-eQ k))) 3 = k := by
  obtain ⟨τ, rfl⟩ := exists_at 3 k
  exact eQ_inj _ _ (neg_injective (rho_lab hb χ hc ρ hρ τ .p3))

theorem pair_of_card {Z : Finset (Fin 4)} (h : Z.card = 2) : ∃ τ : Equiv.Perm (Fin 4), Z = {τ 0, τ 1} := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h
  obtain ⟨τ, h0, h1⟩ := two_points 0 1 i j (by decide) hij
  exact ⟨τ, by rw [h0, h1]⟩

theorem sQ_tau (τ : Equiv.Perm (Fin 4)) : sQ {τ 0, τ 1} = xP τ .p123 :=
  sQ_pair (τ.injective.ne (by decide))

include hc in
theorem rho_p123 (hρ : IsUChoice χ ρ) {Z : Finset (Fin 4)} (h : Z.card = 2) :
    ({pm hb cs (ρ (vt ν .p123 (sQ Z))) 0, pm hb cs (ρ (vt ν .p123 (sQ Z))) 1} : Finset (Fin 4)) = Z := by
  obtain ⟨τ, rfl⟩ := pair_of_card h
  apply sQ_inj
  · exact Finset.card_pair ((pm hb cs _).injective.ne (by decide))
  · exact h
  · rw [sQ_tau, sQ_tau]; exact rho_lab hb χ hc ρ hρ τ .p123

include hc in
theorem cOf_valid (hρ : IsUChoice χ ρ) : (cOf hb cs ρ).Valid := by
  refine ⟨fun Z hZ => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_, fun k h => ?_⟩
  · have hz := rho_p123 hb χ hc ρ hρ hZ
    generalize hπ : pm hb cs (ρ (vt ν .p123 (sQ Z))) = π at hz
    change (({pm hb cs (ρ (vt ν .p123 (sQ Z))) 0, pm hb cs (ρ (vt ν .p123 (sQ Z))) 2} : Finset (Fin 4))).card = 2 ∧
      (({pm hb cs (ρ (vt ν .p123 (sQ Z))) 0, pm hb cs (ρ (vt ν .p123 (sQ Z))) 2} : Finset (Fin 4)) ∩ Z).card = 1
    rw [hπ]
    have hf : ∀ π : Equiv.Perm (Fin 4), ({π 0, π 2} : Finset (Fin 4)).card = 2 ∧
        (({π 0, π 2} : Finset (Fin 4)) ∩ {π 0, π 1}).card = 1 := by decide +kernel
    have := hf π
    rwa [hz] at this
  · have h0 := rho_p1 hb χ hc ρ hρ k
    exact absurd ((pm hb cs _).injective (h.trans h0.symm)) (by decide)
  · have h0 := rho_p12 hb χ hc ρ hρ k
    exact absurd ((pm hb cs _).injective (h.trans h0.symm)) (by decide)
  · have h0 := rho_p23 hb χ hc ρ hρ k
    exact absurd ((pm hb cs _).injective (h.trans h0.symm)) (by decide)
  · have h0 := rho_p3 hb χ hc ρ hρ k
    exact absurd ((pm hb cs _).injective (h.trans h0.symm)) (by decide)

include hc in
theorem Tm_n1 (h12 : 12 ∣ χ.order) (hρ : IsUChoice χ ρ) (i : Fin 4) :
    Tm χ ρ w (vt ν .n1 (-eQ i)) = vt ν .n1 (-eQ (pm hb cs w i)) := by
  obtain ⟨τ, rfl⟩ := exists_at 0 i
  refine (Tm_lab hb χ hc ρ w h12 τ (l := .n1) (by decide) (by decide)).trans ?_
  exact congrArg (vt ν .n1) (rho_lab hb χ hc ρ hρ (pm hb cs w * τ) .n1)

include hc in
theorem Tm_n3 (h12 : 12 ∣ χ.order) (hρ : IsUChoice χ ρ) (i : Fin 4) :
    Tm χ ρ w (vt ν .n3 (eQ i)) = vt ν .n3 (eQ (pm hb cs w i)) := by
  obtain ⟨τ, rfl⟩ := exists_at 3 i
  refine (Tm_lab hb χ hc ρ w h12 τ (l := .n3) (by decide) (by decide)).trans ?_
  exact congrArg (vt ν .n3) (rho_lab hb χ hc ρ hρ (pm hb cs w * τ) .n3)

include hc in
theorem Tm_p1 (h12 : 12 ∣ χ.order) (i : Fin 4) :
    Tm χ ρ w (vt ν .p1 (eQ i)) = vt ν .p12 (-eQ ((cOf hb cs ρ).fP (pm hb cs w i))) := by
  obtain ⟨τ, rfl⟩ := exists_at 0 i
  exact Tm_lab hb χ hc ρ w h12 τ (l := .p1) (by decide) (by decide)

include hc in
theorem Tm_p12 (h12 : 12 ∣ χ.order) (i : Fin 4) :
    Tm χ ρ w (vt ν .p12 (-eQ i)) = vt ν .p1 (eQ ((cOf hb cs ρ).gP (pm hb cs w i))) := by
  obtain ⟨τ, rfl⟩ := exists_at 2 i
  exact Tm_lab hb χ hc ρ w h12 τ (l := .p12) (by decide) (by decide)

include hc in
theorem Tm_p23 (h12 : 12 ∣ χ.order) (i : Fin 4) :
    Tm χ ρ w (vt ν .p23 (eQ i)) = vt ν .p3 (-eQ ((cOf hb cs ρ).fQ (pm hb cs w i))) := by
  obtain ⟨τ, rfl⟩ := exists_at 1 i
  exact Tm_lab hb χ hc ρ w h12 τ (l := .p23) (by decide) (by decide)

include hc in
theorem Tm_p3 (h12 : 12 ∣ χ.order) (i : Fin 4) :
    Tm χ ρ w (vt ν .p3 (-eQ i)) = vt ν .p23 (eQ ((cOf hb cs ρ).gQ (pm hb cs w i))) := by
  obtain ⟨τ, rfl⟩ := exists_at 3 i
  exact Tm_lab hb χ hc ρ w h12 τ (l := .p3) (by decide) (by decide)

include hc in
theorem Tm_p123 (h12 : 12 ∣ χ.order) {Z : Finset (Fin 4)} (hZ : Z.card = 2) :
    Tm χ ρ w (vt ν .p123 (sQ Z)) =
      vt ν .p123 (sQ ((cOf hb cs ρ).h (Z.map (pm hb cs w).toEmbedding))) := by
  obtain ⟨τ, rfl⟩ := pair_of_card hZ
  have e : ({τ 0, τ 1} : Finset (Fin 4)).map (pm hb cs w).toEmbedding =
      {(pm hb cs w * τ) 0, (pm hb cs w * τ) 1} := by
    rw [Finset.map_insert, Finset.map_singleton]; rfl
  rw [e, sQ_tau]
  refine (Tm_lab hb χ hc ρ w h12 τ (l := .p123) (by decide) (by decide)).trans ?_
  change vt ν .p123 _ = _
  congr 1
  change _ = sQ {pm hb cs (ρ (vt ν .p123 (sQ {(pm hb cs w * τ) 0, (pm hb cs w * τ) 1}))) 0,
    pm hb cs (ρ (vt ν .p123 (sQ {(pm hb cs w * τ) 0, (pm hb cs w * τ) 1}))) 2}
  rw [sQ_pair ((pm hb cs _).injective.ne (by decide)), sQ_tau]
  rfl

/-- The set of vertices of `CPF(W)` that an atom of the model stands for. -/
noncomputable def real (ν : Fin 3 → B) : Atom → Finset (CPFVtx B)
  | .A i => {vt ν .n1 (-eQ i)}
  | .C i => {vt ν .n3 (eQ i)}
  | .I Z => {vt ν .p123 (sQ Z)}
  | .P i j => {vt ν .p1 (eQ i), vt ν .p12 (-eQ j)}
  | .Q i j => {vt ν .p23 (eQ i), vt ν .p3 (-eQ j)}

theorem real_inA (a : Atom) : ∀ v ∈ real ν a, InA ν v := by
  intro v hv
  cases a <;> simp only [real, Finset.mem_insert, Finset.mem_singleton] at hv
  · subst hv; exact ⟨_, rfl⟩
  · subst hv; exact ⟨_, rfl⟩
  · subst hv; exact ⟨_, rfl⟩
  · rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

theorem real_ne (a : Atom) : (real ν a).Nonempty := by
  cases a <;> simp [real]

/-- A pair of labels at one position is a face. -/
theorem pair_face (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (τ : Equiv.Perm (Fin 4)) (l m : L) (h : compL l m) (h' : compL m l) :
    {vt ν l (xP τ l), vt ν m (xP τ m)} ∈ cpf cs χ := by
  have := face_of_labels hb χ hc τ {l, m} (by
    intro a ha b hb' hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
    rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · exact h'
    · exact absurd rfl hab)
  simpa [Finset.image_insert] using this

theorem mem_orb {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} {A : Finset (AtomOf V)} :
    A ∈ orbitC Y T ↔ (∀ α ∈ A, α.val ∈ atoms Y T) ∧ A.biUnion AtomOf.val ∈ Y := by
  rw [F16.OrbitApi.mem_orbitC_iff]
  refine and_congr_left fun _ => ⟨fun h α hα => ?_, fun h α hα => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (h hα); exact hs
  · exact Finset.mem_map.2 ⟨α.val, h α hα, rfl⟩

theorem atom_single {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} {v : V} (hv : {v} ∈ Y)
    (h : T v = v) : {v} ∈ atoms Y T := by
  rw [F16.OrbitApi.mem_atoms_iff]
  refine ⟨hv, by simp, by simp [h], fun t _ hts hne _ => ?_⟩
  rcases Finset.subset_singleton_iff.1 hts with rfl | rfl
  · exact absurd hne (by simp)
  · rfl

theorem atom_pair {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V} {v v' : V} (hv : {v, v'} ∈ Y)
    (h : T v = v') (h' : T v' = v) : {v, v'} ∈ atoms Y T := by
  rw [F16.OrbitApi.mem_atoms_iff]
  refine ⟨hv, by simp, by simp [Finset.image_insert, h, h', Finset.pair_comm], fun t _ hts hne hT => ?_⟩
  refine Finset.Subset.antisymm hts ?_
  obtain ⟨x, hx⟩ := hne
  have hxt : T x ∈ t := by
    have h := Finset.mem_image_of_mem T hx
    rwa [hT] at h
  have := hts hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · rw [h] at hxt
    exact Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hxt⟩
  · rw [h'] at hxt
    exact Finset.insert_subset_iff.2 ⟨hxt, Finset.singleton_subset_iff.2 hx⟩

include hc in

theorem real_mem_atoms (h12 : 12 ∣ χ.order) (hρ : IsUChoice χ ρ) {a : Atom}
    (ha : Present (cOf hb cs ρ) (pm hb cs w) a) : real ν a ∈ atoms (cpf cs χ) (Tm χ ρ w) := by
  cases a with
  | A i =>
    have h : pm hb cs w i = i := ha
    refine atom_single ?_ (by rw [Tm_n1 hb χ hc ρ w h12 hρ, h])
    obtain ⟨τ, rfl⟩ := exists_at 0 i
    exact single_face hb χ hc τ .n1
  | C i =>
    have h : pm hb cs w i = i := ha
    refine atom_single ?_ (by rw [Tm_n3 hb χ hc ρ w h12 hρ, h])
    obtain ⟨τ, rfl⟩ := exists_at 3 i
    exact single_face hb χ hc τ .n3
  | I Z =>
    obtain ⟨hZ, h⟩ : Z.card = 2 ∧ _ := ha
    refine atom_single ?_ (by rw [Tm_p123 hb χ hc ρ w h12 hZ, h])
    obtain ⟨τ, rfl⟩ := pair_of_card hZ
    rw [sQ_tau]
    exact single_face hb χ hc τ .p123
  | P i j =>
    obtain ⟨hij, h1, h2⟩ : i ≠ j ∧ _ ∧ _ := ha
    refine atom_pair ?_ (by rw [Tm_p1 hb χ hc ρ w h12, h1]) (by rw [Tm_p12 hb χ hc ρ w h12, h2])
    obtain ⟨τ, rfl, rfl⟩ := two_points 0 2 i j (by decide) hij
    exact pair_face hb χ hc τ .p1 .p12 (by decide +kernel) (by decide +kernel)
  | Q i j =>
    obtain ⟨hij, h1, h2⟩ : i ≠ j ∧ _ ∧ _ := ha
    refine atom_pair ?_ (by rw [Tm_p23 hb χ hc ρ w h12, h1]) (by rw [Tm_p3 hb χ hc ρ w h12, h2])
    obtain ⟨τ, rfl, rfl⟩ := two_points 1 3 i j (by decide) hij
    exact pair_face hb χ hc τ .p23 .p3 (by decide +kernel) (by decide +kernel)

include hc in

theorem atoms_real (h12 : 12 ∣ χ.order) (hρ : IsUChoice χ ρ) {s : Finset (CPFVtx B)}
    (hs : s ∈ atoms (cpf cs χ) (Tm χ ρ w)) {v : CPFVtx B} (hv : v ∈ s) (hA : InA ν v) :
    ∃ a, Present (cOf hb cs ρ) (pm hb cs w) a ∧ real ν a = s := by
  obtain ⟨hsY, -, hsT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hs
  have hT : ∀ x ∈ s, Tm χ ρ w x ∈ s := fun x hx => by
    have h := Finset.mem_image_of_mem (Tm χ ρ w) hx
    rwa [hsT] at h
  obtain ⟨τ, hτ1, hτ2⟩ := face_labels hb χ hc hsY
  -- a vertex of `s` with label `l` has the point `x_l` moved by `τ`
  have hpt : ∀ l x, vt ν l x ∈ s → x = xP τ l := fun l x h => ((vt_inj hb).1 (hτ1 _ h l rfl)).2
  have fin : ∀ a, Present (cOf hb cs ρ) (pm hb cs w) a → real ν a ⊆ s →
      ∃ a, Present (cOf hb cs ρ) (pm hb cs w) a ∧ real ν a = s := by
    intro a ha hsub
    obtain ⟨h1, h2, h3, -⟩ := F16.OrbitApi.mem_atoms_iff.1 (real_mem_atoms hb χ hc ρ w h12 hρ ha)
    exact ⟨a, ha, hmin _ h1 hsub h2 h3⟩
  have hinj : ∀ {i j : Fin 4}, -eQ i = -eQ j → i = j := fun h => eQ_inj _ _ (neg_injective h)
  obtain ⟨l, hl⟩ := hA
  have hv' := hτ1 v hv l hl
  subst hv'
  have hTv := hT _ hv
  cases l with
  | n1 =>
    rw [show xP τ .n1 = -eQ (τ 0) from rfl, Tm_n1 hb χ hc ρ w h12 hρ] at hTv
    exact fin (.A (τ 0)) (hinj (hpt _ _ hTv)) (Finset.singleton_subset_iff.2 hv)
  | n3 =>
    rw [show xP τ .n3 = eQ (τ 3) from rfl, Tm_n3 hb χ hc ρ w h12 hρ] at hTv
    exact fin (.C (τ 3)) (eQ_inj _ _ (hpt _ _ hTv)) (Finset.singleton_subset_iff.2 hv)
  | n2 =>
    have hr := Tm_root hb χ hc ρ w (v := vt ν .n2 (xP τ .n2)) (l := .n2) rfl
    rw [show fL .n2 = .p2 from rfl] at hr
    exact absurd (hτ2 _ hv _ hTv .n2 .p2 rfl hr (by decide)) not_comp_two.1
  | p2 =>
    have hr := Tm_root hb χ hc ρ w (v := vt ν .p2 (xP τ .p2)) (l := .p2) rfl
    rw [show fL .p2 = .n2 from rfl] at hr
    exact absurd (hτ2 _ hv _ hTv .p2 .n2 rfl hr (by decide)) not_comp_two.2
  | p123 =>
    have hZ : ({τ 0, τ 1} : Finset (Fin 4)).card = 2 := Finset.card_pair (τ.injective.ne (by decide))
    rw [← sQ_tau] at hTv hv
    rw [Tm_p123 hb χ hc ρ w h12 hZ] at hTv
    refine fin (.I {τ 0, τ 1}) ⟨hZ, ?_⟩ (Finset.singleton_subset_iff.2 hv)
    apply sQ_inj _ _ ((cOf_valid hb χ hc ρ hρ).1 _ (by rw [Finset.card_map]; exact hZ)).1 hZ
    rw [sQ_tau]; exact hpt _ _ hTv
  | p1 =>
    rw [show xP τ .p1 = eQ (τ 0) from rfl] at hTv hv
    have hTT := hT _ hTv
    rw [Tm_p1 hb χ hc ρ w h12] at hTv hTT
    have h1 : (cOf hb cs ρ).fP (pm hb cs w (τ 0)) = τ 2 := hinj (hpt _ _ hTv)
    rw [h1] at hTv hTT
    rw [Tm_p12 hb χ hc ρ w h12] at hTT
    have h2 : (cOf hb cs ρ).gP (pm hb cs w (τ 2)) = τ 0 := eQ_inj _ _ (hpt _ _ hTT)
    exact fin (.P (τ 0) (τ 2)) ⟨τ.injective.ne (by decide), h1, h2⟩
      (Finset.insert_subset_iff.2 ⟨hv, Finset.singleton_subset_iff.2 hTv⟩)
  | p12 =>
    rw [show xP τ .p12 = -eQ (τ 2) from rfl] at hTv hv
    have hTT := hT _ hTv
    rw [Tm_p12 hb χ hc ρ w h12] at hTv hTT
    have h2 : (cOf hb cs ρ).gP (pm hb cs w (τ 2)) = τ 0 := eQ_inj _ _ (hpt _ _ hTv)
    rw [h2] at hTv hTT
    rw [Tm_p1 hb χ hc ρ w h12] at hTT
    have h1 : (cOf hb cs ρ).fP (pm hb cs w (τ 0)) = τ 2 := hinj (hpt _ _ hTT)
    exact fin (.P (τ 0) (τ 2)) ⟨τ.injective.ne (by decide), h1, h2⟩
      (Finset.insert_subset_iff.2 ⟨hTv, Finset.singleton_subset_iff.2 hv⟩)
  | p23 =>
    rw [show xP τ .p23 = eQ (τ 1) from rfl] at hTv hv
    have hTT := hT _ hTv
    rw [Tm_p23 hb χ hc ρ w h12] at hTv hTT
    have h1 : (cOf hb cs ρ).fQ (pm hb cs w (τ 1)) = τ 3 := hinj (hpt _ _ hTv)
    rw [h1] at hTv hTT
    rw [Tm_p3 hb χ hc ρ w h12] at hTT
    have h2 : (cOf hb cs ρ).gQ (pm hb cs w (τ 3)) = τ 1 := eQ_inj _ _ (hpt _ _ hTT)
    exact fin (.Q (τ 1) (τ 3)) ⟨τ.injective.ne (by decide), h1, h2⟩
      (Finset.insert_subset_iff.2 ⟨hv, Finset.singleton_subset_iff.2 hTv⟩)
  | p3 =>
    rw [show xP τ .p3 = -eQ (τ 3) from rfl] at hTv hv
    have hTT := hT _ hTv
    rw [Tm_p3 hb χ hc ρ w h12] at hTv hTT
    have h2 : (cOf hb cs ρ).gQ (pm hb cs w (τ 3)) = τ 1 := eQ_inj _ _ (hpt _ _ hTv)
    rw [h2] at hTv hTT
    rw [Tm_p23 hb χ hc ρ w h12] at hTT
    have h1 : (cOf hb cs ρ).fQ (pm hb cs w (τ 1)) = τ 3 := hinj (hpt _ _ hTT)
    exact fin (.Q (τ 1) (τ 3)) ⟨τ.injective.ne (by decide), h1, h2⟩
      (Finset.insert_subset_iff.2 ⟨hTv, Finset.singleton_subset_iff.2 hv⟩)

/-- An atom of the model in a face at position `τ` is one of the five standard atoms. -/
theorem real_std (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) : ∃ τ : Equiv.Perm (Fin 4),
      (∀ v ∈ s, ∀ v' ∈ s, ∀ l m, v.root = emV ν (labQ l) → v'.root = emV ν (labQ m) → l ≠ m → compL l m) ∧
      ∀ (c : Choice) (w : Equiv.Perm (Fin 4)) (a : Atom), Present c w a → real ν a ⊆ s →
        ∃ k, a = std τ k ∧ (∀ l ∈ labs k, ∃ x, vt ν l x ∈ real ν a) ∧ ∀ l x, vt ν l x ∈ real ν a → l ∈ labs k := by
  obtain ⟨τ, h1, h2⟩ := face_labels hb χ hc hs
  refine ⟨τ, h2, fun c w a ha hsub => ?_⟩
  have hpt : ∀ l x, vt ν l x ∈ s → x = xP τ l := fun l x h => ((vt_inj hb).1 (h1 _ h l rfl)).2
  have hinj : ∀ {i j : Fin 4}, -eQ i = -eQ j → i = j := fun h => eQ_inj _ _ (neg_injective h)
  cases a with
  | A i =>
    have e : i = τ 0 := hinj (hpt _ _ (hsub (Finset.mem_singleton_self _)))
    refine ⟨0, by rw [e]; rfl, ?_, ?_⟩
    · intro l hl; rw [Finset.mem_singleton.1 (show l ∈ ({.n1} : Finset L) from hl)]
      exact ⟨_, Finset.mem_singleton_self _⟩
    · intro l x h; rw [((vt_inj hb).1 (Finset.mem_singleton.1 h)).1]; decide
  | C i =>
    have e : i = τ 3 := eQ_inj _ _ (hpt _ _ (hsub (Finset.mem_singleton_self _)))
    refine ⟨1, by rw [e]; rfl, ?_, ?_⟩
    · intro l hl; rw [Finset.mem_singleton.1 (show l ∈ ({.n3} : Finset L) from hl)]
      exact ⟨_, Finset.mem_singleton_self _⟩
    · intro l x h; rw [((vt_inj hb).1 (Finset.mem_singleton.1 h)).1]; decide
  | I Z =>
    have e : Z = {τ 0, τ 1} := by
      apply sQ_inj _ _ ha.1 (Finset.card_pair (τ.injective.ne (by decide)))
      rw [sQ_tau]; exact hpt _ _ (hsub (Finset.mem_singleton_self _))
    refine ⟨2, by rw [e]; rfl, ?_, ?_⟩
    · intro l hl; rw [Finset.mem_singleton.1 (show l ∈ ({.p123} : Finset L) from hl)]
      exact ⟨_, Finset.mem_singleton_self _⟩
    · intro l x h; rw [((vt_inj hb).1 (Finset.mem_singleton.1 h)).1]; decide
  | P i j =>
    have e1 : i = τ 0 := eQ_inj _ _ (hpt .p1 _ (hsub (by simp [real])))
    have e2 : j = τ 2 := hinj (hpt .p12 _ (hsub (by simp [real])))
    refine ⟨3, by rw [e1, e2]; rfl, ?_, ?_⟩
    · intro l hl
      have hl' : l = .p1 ∨ l = .p12 := by simpa [labs] using hl
      rcases hl' with rfl | rfl
      · exact ⟨_, Finset.mem_insert_self _ _⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · intro l x h
      have h' : vt ν l x = vt ν .p1 (eQ i) ∨ vt ν l x = vt ν .p12 (-eQ j) := by simpa [real] using h
      rcases h' with h' | h' <;> rw [((vt_inj hb).1 h').1] <;> decide
  | Q i j =>
    have e1 : i = τ 1 := eQ_inj _ _ (hpt .p23 _ (hsub (by simp [real])))
    have e2 : j = τ 3 := hinj (hpt .p3 _ (hsub (by simp [real])))
    refine ⟨4, by rw [e1, e2]; rfl, ?_, ?_⟩
    · intro l hl
      have hl' : l = .p23 ∨ l = .p3 := by simpa [labs] using hl
      rcases hl' with rfl | rfl
      · exact ⟨_, Finset.mem_insert_self _ _⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · intro l x h
      have h' : vt ν l x = vt ν .p23 (eQ i) ∨ vt ν l x = vt ν .p3 (-eQ j) := by simpa [real] using h
      rcases h' with h' | h' <;> rw [((vt_inj hb).1 h').1] <;> decide

theorem real_adj (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    {c : Choice} {w : Equiv.Perm (Fin 4)} {a b : Atom} (ha : Present c w a) (hb' : Present c w b) (hab : a ≠ b)
    (hs : real ν a ∪ real ν b ∈ cpf cs χ) : Adj1 a b ∨ Adj1 b a := by
  obtain ⟨τ, h2, h⟩ := real_std hb χ hc hs
  obtain ⟨k, e, hk, -⟩ := h c w a ha Finset.subset_union_left
  obtain ⟨k', e', hk', -⟩ := h c w b hb' Finset.subset_union_right
  have hne : k ≠ k' := by rintro rfl; exact hab (e.trans e'.symm)
  have := std_adj τ k k' hne (fun l hl m hm => by
    obtain ⟨x, hx⟩ := hk l hl
    obtain ⟨y, hy⟩ := hk' m hm
    exact h2 _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_right _ hy) l m rfl rfl
      (fun hlm => hne (labs_disj k k' l hl (hlm ▸ hm))))
  rw [Bool.or_eq_true, adj1b_iff, adj1b_iff] at this
  rw [e, e']; exact this

/-- The present atoms of the model give different sets of vertices. -/
theorem real_inj (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    {c : Choice} {w : Equiv.Perm (Fin 4)} {a b : Atom} (ha : Present c w a) (hb' : Present c w b)
    (hs : real ν a ∈ cpf cs χ) (h : real ν a = real ν b) : a = b := by
  obtain ⟨τ, -, hh⟩ := real_std hb χ hc hs
  obtain ⟨k, e, hk, -⟩ := hh c w a ha (Finset.Subset.refl _)
  obtain ⟨k', e', -, hk'⟩ := hh c w b hb' (by rw [h])
  obtain ⟨l, hl⟩ := labs_ne k
  obtain ⟨x, hx⟩ := hk l hl
  rw [h] at hx
  rw [e, e', labs_disj k k' l hl (hk' l x hx)]

/-! ### The bridge -/

include hc in
/-- **The bridge, for one element**: if `K_ρ(w)` is Cohen-Macaulay over `ℤ`, and `w` moves the four points as a permutation
whose graph has an edge, then the graph of the model is connected. -/
theorem graph_connected (h12 : 12 ∣ χ.order) (hρ : IsUChoice χ ρ) (hK : F1.IsCM (Krho cs χ ρ w))
    {x y : {a : Atom // Present (cOf hb cs ρ) (pm hb cs w) a}}
    (hxy : x.1 ≠ y.1) (hE : real ν x.1 ∪ real ν y.1 ∈ cpf cs χ) :
    (G (cOf hb cs ρ) (pm hb cs w)).Connected := by
  classical
  set Y := cpf cs χ with hYdef
  set T := Tm χ ρ w with hTdef
  have hKe : Krho cs χ ρ w = orbitC Y T := rfl
  rw [hKe] at hK
  have hYc : F1.IsComplex Y := F16.CpfApi.cpf_isComplex cs χ
  obtain ⟨hKc, hKh⟩ := hK
  -- a maximal set of atoms off the block
  let OffA : AtomOf (CPFVtx B) → Prop := fun α => ∀ v ∈ α.val, Off ν v.root
  let F := (orbitC Y T).filter fun A => ∀ α ∈ A, OffA α
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨hKc.1, by simp⟩⟩
  obtain ⟨σ, hσF, hσmax⟩ := F.exists_max_image Finset.card hFne
  obtain ⟨hσK, hσO⟩ := Finset.mem_filter.1 hσF
  have hσY : σ.biUnion AtomOf.val ∈ Y := (mem_orb.1 hσK).2
  have hσA : ∀ α ∈ σ, α.val ∈ atoms Y T := (mem_orb.1 hσK).1
  have hσU : ∀ v ∈ σ.biUnion AtomOf.val, Off ν v.root := by
    intro v hv
    obtain ⟨α, hα, hvα⟩ := Finset.mem_biUnion.1 hv
    exact hσO α hα v hvα
  let X := F1.link (orbitC Y T) σ
  have hXm : ∀ t, t ∈ X ↔ t ∈ orbitC Y T ∧ Disjoint t σ ∧ t ∪ σ ∈ orbitC Y T := fun t => by
    simp only [X, F1.link, Finset.mem_filter]
  have hXc : F1.IsComplex X := by
    refine ⟨(hXm _).2 ⟨hKc.1, by simp, by simpa using hσK⟩, fun s hs t ht => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (hXm _).1 hs
    exact (hXm _).2 ⟨hKc.2 _ h1 _ ht, h2.mono_left ht, hKc.2 _ h3 _ (Finset.union_subset_union_left ht)⟩
  let P := {a : Atom // Present (cOf hb cs ρ) (pm hb cs w) a}
  let em : P → AtomOf (CPFVtx B) := fun a => ⟨real ν a.1⟩
  have hat : ∀ a : P, real ν a.1 ∈ atoms Y T := fun a => real_mem_atoms hb χ hc ρ w h12 hρ a.2
  have haY : ∀ a : P, real ν a.1 ∈ Y := fun a => (F16.OrbitApi.mem_atoms_iff.1 (hat a)).1
  have hemO : ∀ a : P, em a ∉ σ := by
    intro a ha
    obtain ⟨v, hv⟩ := real_ne (ν := ν) a.1
    exact not_inA_off hb (real_inA a.1 v hv) (hσO _ ha v hv)
  -- a face on the block gives a face of the link
  have hlink : ∀ S : Finset P, (S.biUnion fun a => real ν a.1) ∈ Y → S.image em ∈ X := by
    intro S hS
    have hU : (S.image em).biUnion AtomOf.val = S.biUnion fun a => real ν a.1 := by
      rw [Finset.image_biUnion]
    have hA : ∀ α ∈ S.image em, α.val ∈ atoms Y T := by
      intro α hα
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hα
      exact hat a
    refine (hXm _).2 ⟨mem_orb.2 ⟨hA, by rw [hU]; exact hS⟩, ?_,
      mem_orb.2 ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_left]
      intro α hα
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hα
      exact hemO a
    · intro α hα
      rcases Finset.mem_union.1 hα with h | h
      · exact hA α h
      · exact hσA α h
    · rw [Finset.union_biUnion, hU]
      refine face_union hb χ hS hσY ?_ hσU
      intro v hv
      obtain ⟨a, _, hva⟩ := Finset.mem_biUnion.1 hv
      exact real_inA a.1 v hva
  have hv1 : ∀ a : P, {em a} ∈ X := fun a => by
    have := hlink {a} (by simpa using haY a)
    simpa using this
  -- every vertex of the link is an atom on the block
  have hback : ∀ α, {α} ∈ X → ∃ a : P, em a = α := by
    intro α hα
    obtain ⟨h1, h2, h3⟩ := (hXm _).1 hα
    have hαa : α.val ∈ atoms Y T := (mem_orb.1 h1).1 α (by simp)
    obtain ⟨hαY, hαn, hαT, hαm⟩ := F16.OrbitApi.mem_atoms_iff.1 hαa
    by_cases hO : ∀ v ∈ α.val, Off ν v.root
    · exfalso
      have hmem : {α} ∪ σ ∈ F := Finset.mem_filter.2 ⟨h3, fun β hβ => by
        rcases Finset.mem_union.1 hβ with h | h
        · rw [Finset.mem_singleton.1 h]; exact hO
        · exact hσO β h⟩
      have := hσmax _ hmem
      rw [Finset.card_union_of_disjoint h2, Finset.card_singleton] at this
      omega
    · push Not at hO
      obtain ⟨v, hv, hvO⟩ := hO
      have hvA : InA ν v := (face_dich hb χ hαY hv).resolve_right hvO
      obtain ⟨a, ha, hra⟩ := atoms_real hb χ hc ρ w h12 hρ hαa hv hvA
      exact ⟨⟨a, ha⟩, by simp only [em, hra]⟩
  have heinj : Function.Injective em := fun a b h =>
    Subtype.ext (real_inj hb χ hc a.2 b.2 (haY a) (congrArg AtomOf.val h))
  -- the link has an edge
  have hedge : ({em x, em y} : Finset (AtomOf (CPFVtx B))) ∈ X := by
    have := hlink {x, y} (by simpa [Finset.biUnion_insert] using hE)
    simpa [Finset.image_insert] using this
  have hdim : (0 : ℤ) < F1.dim X := by
    have h := card_le_of_mem hedge
    rw [Finset.card_pair (heinj.ne (fun e => hxy (congrArg Subtype.val e)))] at h
    push_cast at h; omega
  have h0 : Subsingleton (F1.homology X 0) := hKh σ hσK 0 hdim
  refine { preconnected := fun a b => ?_, nonempty := ⟨x⟩ }
  have hcl := closed_of_homology_zero X hXc h0
    (fun α => ∃ b : P, em b = α ∧ (G (cOf hb cs ρ) (pm hb cs w)).Reachable a b) ?_ (hv1 a) (hv1 b)
    ⟨a, rfl, SimpleGraph.Reachable.refl a⟩
  · obtain ⟨b', hb', hr⟩ := hcl
    rwa [heinj hb'] at hr
  · rintro α β hαβ hE' ⟨a', rfl, hr⟩
    obtain ⟨b', rfl⟩ := hback β (hXc.2 _ hE' _ (by simp))
    refine ⟨b', rfl, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    have hne : a'.1 ≠ b'.1 := fun e => hαβ (congrArg em (Subtype.ext e))
    refine real_adj hb χ hc a'.2 b'.2 hne ?_
    have := (mem_orb.1 ((hXm _).1 hE').1).2
    simpa [Finset.biUnion_insert, em] using this

end Atoms

section Final

open L85NonsplitCore

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {ν : Fin 3 → B}
variable {W : Type} [Group W] {cs : CoxeterSystem M W}

theorem pointV_eq (ν : Fin 3 → B) (i : Fin 4) : pointV ν i = emV ν (eQ i) := by
  have h : ∀ k : Fin 3, simpleRoot (ν k) = emV ν (Pi.single k 1) := fun k => (emV_single k).symm
  have h0 : (3/4 : ℝ) • simpleRoot (ν 0) + (1/2 : ℝ) • simpleRoot (ν 1) + (1/4 : ℝ) • simpleRoot (ν 2) =
      emV ν (eQ 0) := by
    simp [emV, eQ, simpleRoot, Fin.sum_univ_three]
  have h1 : eQ 1 = eQ 0 - Pi.single 0 1 := by decide +kernel
  have h2 : eQ 2 = eQ 0 - Pi.single 0 1 - Pi.single 1 1 := by decide +kernel
  have h3 : eQ 3 = eQ 0 - Pi.single 0 1 - Pi.single 1 1 - Pi.single 2 1 := by decide +kernel
  fin_cases i
  · exact h0
  · change _ - _ = emV ν (eQ 1)
    rw [h0, h1, emV_sub, h]
  · change _ - _ - _ = emV ν (eQ 2)
    rw [h0, h2, emV_sub, emV_sub, h, h]
  · change _ - _ - _ - _ = emV ν (eQ 3)
    rw [h0, h3, emV_sub, emV_sub, emV_sub, h, h, h]

theorem block_of_component (h : IsA3Component M ν) : Block M ν CA3 where
  inj i j hij := by
    have h1 := h.path i j
    rw [hij, M.diagonal] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    split_ifs at h1 <;> omega
  cart i j := by
    rw [h.path]
    fin_cases i <;> fin_cases j <;> simp [CA3, Real.cos_pi_div_two, Real.cos_pi_div_three, Real.cos_pi]
  off := h.off

theorem pm_mul (hb : Block M ν CA3) (u v : W) : pm hb cs (u * v) = pm hb cs u * pm hb cs v :=
  pm_unique hb _ _ fun k => by rw [map_mul, Module.End.mul_apply, pm_spec hb, pm_spec hb]; rfl

theorem pm_one (hb : Block M ν CA3) : pm hb cs 1 = 1 := pm_unique hb _ _ fun k => by simp

theorem pm_inv (hb : Block M ν CA3) (u : W) : pm hb cs u⁻¹ = (pm hb cs u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pm_mul, inv_mul_cancel, pm_one]

theorem pm_simple (hb : Block M ν CA3) (i : Fin 3) : pm hb cs (cs.simple (ν i)) = Equiv.swap i.castSucc i.succ :=
  pm_unique hb _ _ fun k => by rw [simple_emV_on cs hb, reflQ_eQ]

theorem exists_good_lift (hb : Block M ν CA3) (cs : CoxeterSystem M W) (t : Equiv.Perm Pt) :
    ∃ w ∈ Subgroup.closure (Set.range fun i => cs.simple (ν i)), pm hb cs w = t ∧
      ((∃ i j, i ≠ j ∧ t = Equiv.swap i j) → cs.IsReflection w) := by
  by_cases h : ∃ i j, i ≠ j ∧ t = Equiv.swap i j
  · obtain ⟨i, j, hij, rfl⟩ := h
    obtain ⟨τ, rfl, rfl⟩ := two_points 0 1 i j (by decide) hij
    obtain ⟨g, hg, hgτ⟩ := exists_lift (cs := cs) hb τ
    refine ⟨g * cs.simple (ν 0) * g⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (Subgroup.subset_closure ⟨0, rfl⟩))
      (Subgroup.inv_mem _ hg), ?_, fun _ => ⟨g, ν 0, rfl⟩⟩
    rw [pm_mul, pm_mul, pm_inv, hgτ, pm_simple, Equiv.swap_apply_apply]; rfl
  · obtain ⟨w, hw, hwt⟩ := exists_lift (cs := cs) hb t
    exact ⟨w, hw, hwt, fun h' => absurd h' h⟩

theorem four_dvd (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i) : 4 ∣ χ.order := by
  set f : (B →₀ ℝ) → (B →₀ ℝ) :=
    fun v => CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v with hf
  have hstep : ∀ k, f (emV ν (eQ k)) = emV ν (eQ (![1, 3, 0, 2] k)) := fun k => by
    simp only [hf]
    rw [map_mul, Module.End.mul_apply, prod_emV cs hb χ hc, prod_emV cs hb χ hc, c_eQ]
  have h2 : ¬ Function.IsPeriodicPt f (2 ^ 1) (emV ν (eQ 0)) := by
    intro h
    have h' : f (f (emV ν (eQ 0))) = emV ν (eQ 0) := h
    rw [hstep, hstep] at h'
    exact absurd (eQ_inj _ _ (emV_inj hb h')) (by decide)
  have h4 : Function.IsPeriodicPt f (2 ^ (1 + 1)) (emV ν (eQ 0)) := by
    change f (f (f (f (emV ν (eQ 0))))) = emV ν (eQ 0)
    rw [hstep, hstep, hstep, hstep]; rfl
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm := Function.minimalPeriod_eq_prime_pow h2 h4
  have hn : Function.IsPeriodicPt f χ.order (emV ν (eQ 0)) := by
    change f^[χ.order] _ = _
    have e : ∀ n v, f^[n] v = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ n) v := by
      intro n v
      rw [map_pow, Module.End.pow_apply]
    rw [e, Bicolouring.order, pow_orderOf_eq_one, map_one, Module.End.one_apply]
  have := hn.minimalPeriod_dvd
  rw [hm] at this
  exact this

theorem twelve_dvd (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (h3 : 3 ∣ χ.order) : 12 ∣ χ.order :=
  (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) (four_dvd hb χ hc) h3)

variable [Finite W]

/-- `lift t` is an element of `W` that moves the four points of the
component as `t`. -/
theorem bridge [LinearOrder Atom] (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (h12 : 12 ∣ χ.order) (lift : Equiv.Perm Pt → W) (hl : ∀ t, pm hb cs (lift t) = t) :
    BridgeOpen (fun (ρ : {ρ : CPFVtx B → W // IsUChoice χ ρ}) (t : Equiv.Perm Pt) => Krho cs χ ρ.1 (lift t)) := by
  rintro ⟨ρ, hρ⟩
  refine ⟨cOf hb cs ρ, cOf_valid hb χ hc ρ hρ, fun i j hij hK => (step3 _).2 (Or.inr ?_)⟩
  obtain ⟨p, q, hd⟩ := complete4 i j hij
  obtain ⟨x, y, _, _, hx, hy, _⟩ := step4_base_edges (cOf hb cs ρ) hd
  have hpq : p ≠ q := hd.2.2.2.2.2
  have hg : ∀ t, pm hb cs (lift (Equiv.swap i j)) = t → ∀ x y : {a : Atom // Present (cOf hb cs ρ) t a},
      x.1 = .A p → y.1 = .C q → (G (cOf hb cs ρ) t).Connected := by
    rintro t rfl x y hx hy
    refine graph_connected hb χ hc ρ (lift (Equiv.swap i j)) h12 hρ hK (x := x) (y := y) (by rw [hx, hy]; simp) ?_
    rw [hx, hy]
    obtain ⟨τ, rfl, rfl⟩ := two_points 0 3 p q (by decide) hpq
    exact pair_face hb χ hc τ .n1 .n3 (by decide +kernel) (by decide +kernel)
  exact hg _ (hl _) x y hx hy

theorem nonsplit_block (hb : Block M ν CA3) (χ : Bicolouring cs) (hc : ∀ i, χ.colour (ν i) = colA3 i)
    (h12 : 12 ∣ χ.order) (ρ : CPFVtx B → W) (hρ : IsUChoice χ ρ) :
    ∃ w ∈ Subgroup.closure (Set.range fun i => cs.simple (ν i)), cs.IsReflection w ∧
      ¬ F1.IsCM (Krho cs χ ρ w) := by
  letI : LinearOrder Atom := IsWellOrder.linearOrder WellOrderingRel
  choose lift h1 h2 h3 using exists_good_lift (ν := ν) hb cs
  obtain ⟨i, j, hij, hn⟩ := nonsplit_of_bridge _ (bridge hb χ hc h12 lift h2) ⟨ρ, hρ⟩
  exact ⟨lift (Equiv.swap i j), h1 _, h3 _ ⟨i, j, hij, rfl⟩, hn⟩

/-- The library's fixed choice is a `u`-choice. -/
theorem chooseU_isUChoice (χ : Bicolouring cs) : IsUChoice χ (fun v => chooseU χ v.root v.pt) := by
  intro v hv
  obtain ⟨_, u, hu⟩ := (F16.CpfApi.singleton_mem_cpf cs χ v).1 hv
  exact Classical.epsilon_spec (p := fun u : W => CoxeterSystem.geometricRepresentation cs u (xv χ v.root) = v.pt)
    ⟨u, hu.symm⟩

theorem nonsplitComponent : NonsplitComponent := by
  intro B W _ _ M _ _ cs χ ν hν h0 h1 h2 h3 ρ hρ
  have hb := block_of_component hν
  have hc : ∀ i, χ.colour (ν i) = colA3 i := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact nonsplit_block hb χ hc (twelve_dvd hb χ hc h3) ρ hρ

theorem a3_component : IsA3Component A2A3 (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3) where
  path i j := rfl
  off b hb j := by
    rcases b with b | b
    · rfl
    · exact absurd ⟨b, rfl⟩ hb

def CA2 : Fin 2 → Fin 2 → ℚ := ![![2, -1], ![-1, 2]]

theorem a2_block : Block A2A3 (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3) CA2 where
  inj := Sum.inl_injective
  cart i j := by
    have h : A2A3 (Sum.inl i) (Sum.inl j) = if i = j then 1 else 3 := rfl
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [CA2, Real.cos_pi_div_three, Real.cos_pi]
  off b hb j := by
    rcases b with b | b
    · exact absurd ⟨b, rfl⟩ hb
    · rfl

omit [Finite W] in

theorem three_dvd {cs : CoxeterSystem A2A3 W} (χ : Bicolouring cs) : 3 ∣ χ.order := by
  let col : Fin 2 → Bool := fun i => χ.colour (.inl i)
  have hb := a2_block
  have hcol : col 0 ≠ col 1 := by
    intro h
    have hcm := χ.comm (.inl 0) (.inl 1) h
    have h1 := congrArg (fun g => CoxeterSystem.geometricRepresentation cs g (emV Sum.inl ![1, 0])) hcm.eq
    simp only [map_mul, Module.End.mul_apply] at h1
    rw [simple_emV_on cs hb _ 0, simple_emV_on cs hb _ 1, simple_emV_on cs hb _ 1, simple_emV_on cs hb _ 0] at h1
    exact absurd (emV_inj hb h1) (by decide +kernel)
  set f : ((Fin 2 ⊕ Fin 3) →₀ ℝ) → ((Fin 2 ⊕ Fin 3) →₀ ℝ) :=
    fun v => CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v with hf
  have hstep : ∀ x, f (emV Sum.inl x) = emV Sum.inl (prodQ CA2 col true (prodQ CA2 col false x)) := fun x => by
    simp only [hf]
    rw [map_mul, Module.End.mul_apply, prod_emV cs hb χ (col := col) (fun _ => rfl),
      prod_emV cs hb χ (col := col) (fun _ => rfl)]
  have hfin : ∀ col : Fin 2 → Bool, col 0 ≠ col 1 →
      (let g := fun x => prodQ CA2 col true (prodQ CA2 col false x);
        g ![1, 0] ≠ ![1, 0] ∧ g (g (g ![1, 0])) = ![1, 0]) := by decide +kernel
  obtain ⟨g1, g3⟩ := hfin col hcol
  have p1 : ¬ Function.IsFixedPt f (emV Sum.inl ![1, 0]) := by
    intro h
    have h' : f (emV Sum.inl ![1, 0]) = emV Sum.inl ![1, 0] := h
    rw [hstep] at h'
    exact g1 (emV_inj hb h')
  have p3 : Function.IsPeriodicPt f 3 (emV Sum.inl ![1, 0]) := by
    change f (f (f (emV Sum.inl ![1, 0]))) = emV Sum.inl ![1, 0]
    rw [hstep, hstep, hstep]
    exact congrArg _ g3
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm := Function.minimalPeriod_eq_prime p3 p1
  have hn : Function.IsPeriodicPt f χ.order (emV Sum.inl ![1, 0]) := by
    change f^[χ.order] _ = _
    have e : ∀ n v, f^[n] v = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ n) v := by
      intro n v
      rw [map_pow, Module.End.pow_apply]
    rw [e, Bicolouring.order, pow_orderOf_eq_one, map_one, Module.End.one_apply]
  have := hn.minimalPeriod_dvd
  rwa [hm] at this

end Final

section Exists

open L85NonsplitCore

variable {W : Type} [Group W]

def dQ : Fin 3 → Fin 2 → ℚ := ![![2/3, 1/3], ![-1/3, 1/3], ![-1/3, -2/3]]

theorem dQ_inj : ∀ i j, dQ i = dQ j → i = j := by decide +kernel
theorem reflQ_dQ : ∀ i : Fin 2, ∀ k, reflQ CA2 i (dQ k) = dQ (Equiv.swap i.castSucc i.succ k) := by decide +kernel
theorem single_dQ : ∀ i : Fin 2, (Pi.single i 1 : Fin 2 → ℚ) = dQ i.castSucc - dQ i.succ := by decide +kernel

theorem exists_perm2 (cs : CoxeterSystem A2A3 W) (w : W) : ∃ π : Equiv.Perm (Fin 3), ∀ i,
    CoxeterSystem.geometricRepresentation cs w (emV Sum.inl (dQ i)) = emV Sum.inl (dQ (π i)) := by
  refine cs.simple_induction_left (p := fun w => ∃ π : Equiv.Perm (Fin 3), ∀ i,
    CoxeterSystem.geometricRepresentation cs w (emV Sum.inl (dQ i)) = emV Sum.inl (dQ (π i))) w ?_ ?_
  · exact ⟨1, fun i => by simp⟩
  · rintro w b ⟨π, h⟩
    rcases b with i | i
    · refine ⟨Equiv.swap i.castSucc i.succ * π, fun k => ?_⟩
      rw [map_mul, Module.End.mul_apply, h, simple_emV_on cs a2_block, reflQ_dQ]; rfl
    · refine ⟨π, fun k => ?_⟩
      rw [map_mul, Module.End.mul_apply, h, simple_emV_off cs a2_block _ (by simp)]

/-- An element that fixes the points of both blocks is `1`. -/
theorem eq_of_points (cs : CoxeterSystem A2A3 W) {u v : W}
    (h3 : ∀ i, CoxeterSystem.geometricRepresentation cs u (emV Sum.inr (eQ i)) =
      CoxeterSystem.geometricRepresentation cs v (emV Sum.inr (eQ i)))
    (h2 : ∀ i, CoxeterSystem.geometricRepresentation cs u (emV Sum.inl (dQ i)) =
      CoxeterSystem.geometricRepresentation cs v (emV Sum.inl (dQ i))) : u = v := by
  apply F16.Glue.geometricRepresentation_injective cs
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  change CoxeterSystem.geometricRepresentation cs u (simpleRoot b) =
    CoxeterSystem.geometricRepresentation cs v (simpleRoot b)
  rcases b with i | i
  · rw [← emV_single (ν := Sum.inl) i, single_dQ, emV_sub, map_sub, map_sub, h2, h2]
  · rw [← emV_single (ν := Sum.inr) i, single_eQ, emV_sub, map_sub, map_sub, h3, h3]

theorem finite_A2A3 (cs : CoxeterSystem A2A3 W) : Finite W := by
  have hb := block_of_component a3_component
  choose q hq using exists_perm2 cs
  refine Finite.of_injective (fun w => (pm hb cs w, q w)) fun u v h => ?_
  simp only [Prod.mk.injEq] at h
  exact eq_of_points cs (fun i => by rw [pm_spec hb, pm_spec hb, h.1]) (fun i => by rw [hq, hq, h.2])

theorem order_A2A3 (cs : CoxeterSystem A2A3 W) (χ : Bicolouring cs) (h0 : χ.colour (.inr 0) = true)
    (h1 : χ.colour (.inr 1) = false) (h2 : χ.colour (.inr 2) = true) : χ.order = 12 := by
  have hb := block_of_component a3_component
  have hc : ∀ i : Fin 3, χ.colour (Sum.inr i) = colA3 i := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (twelve_dvd hb χ hc (three_dvd χ))
  generalize χ.prod true * χ.prod false = g
  choose q hq using exists_perm2 cs
  have e3 : ∀ (n : ℕ) i, CoxeterSystem.geometricRepresentation cs (g ^ n) (emV Sum.inr (eQ i)) =
      emV Sum.inr (eQ ((pm hb cs g ^ n) i)) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih => intro i; rw [pow_succ', map_mul, Module.End.mul_apply, ih, pm_spec hb, pow_succ']; rfl
  have e2 : ∀ (n : ℕ) i, CoxeterSystem.geometricRepresentation cs (g ^ n) (emV Sum.inl (dQ i)) =
      emV Sum.inl (dQ ((q g ^ n) i)) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih => intro i; rw [pow_succ', map_mul, Module.End.mul_apply, ih, hq, pow_succ']; rfl
  have s4 : ∀ π : Equiv.Perm (Fin 4), π ^ 12 = 1 := by decide +kernel
  have s3 : ∀ π : Equiv.Perm (Fin 3), π ^ 12 = 1 := by decide +kernel
  apply eq_of_points cs
  · intro i; rw [e3, s4]; simp
  · intro i; rw [e2, s3]; simp

theorem col_A3 {B : Type} [Fintype B] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {ν : Fin 3 → B} {χ : Bicolouring cs}
    (h0 : χ.colour (ν 0) = true) (h1 : χ.colour (ν 1) = false) (h2 : χ.colour (ν 2) = true) :
    ∀ i : Fin 3, χ.colour (ν i) = colA3 i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem nonsplitA2A3 : NonsplitA2A3 := by
  intro W _ _ cs χ h0 h1 h2
  exact ⟨order_A2A3 cs χ h0 h1 h2,
    fun ρ hρ => nonsplitComponent _ _ _ cs χ Sum.inr a3_component h0 h1 h2 (three_dvd χ) ρ hρ⟩

theorem recordSRFails : RecordSRFails := by
  intro W _ _ cs χ h0 h1 h2
  obtain ⟨w, -, hr, hw⟩ := (nonsplitA2A3 W cs χ h0 h1 h2).2 _ (chooseU_isUChoice χ)
  exact ⟨w, hr, hw⟩

theorem bridgeStatement : BridgeStatement := by
  intro W _ _ cs χ h0 h1 h2
  have hb := block_of_component a3_component
  choose lift g1 g2 _ using exists_good_lift hb cs
  refine ⟨lift, g1, fun t i => ?_, ?_⟩
  · rw [pointV_eq, pointV_eq, pm_spec hb, g2]
  · intro _
    exact bridge hb χ (col_A3 h0 h1 h2) (by rw [order_A2A3 cs χ h0 h1 h2]) lift g2

theorem sFree : SFree := by
  intro B W _ _ M _ _ cs χ ρ hρ v hv
  obtain ⟨ha, _⟩ := (F16.CpfApi.singleton_mem_cpf cs χ v).1 hv
  have hne : Nonempty B := by
    by_contra h
    haveI := not_nonempty_iff.1 h
    exact HXBRGAux.aPos_ne_zero cs ha (Subsingleton.elim _ _)
  have h := (HXBRGAux.main_aux (Fintype.card B) B W M cs le_rfl hne χ).1 v.root ha (ρ v)
  rw [hρ v hv] at h
  exact h

/-- Two nodes with bond 2 commute. -/
theorem commute_of_two {B : Type} {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {x y : B} (h : x = y ∨ M x y = 2) :
    Commute (cs.simple x) (cs.simple y) := by
  rcases h with rfl | h
  · exact Commute.refl _
  · have h1 := cs.simple_mul_simple_pow x y
    rw [h, pow_two] at h1
    have h2 := mul_eq_one_iff_eq_inv.1 h1
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
    exact h2

theorem notEmpty : NotEmpty := by
  refine ⟨fun W _ cs => finite_A2A3 cs, ?_⟩
  let cs := A2A3.toCoxeterSystem
  haveI := finite_A2A3 cs
  let col : Fin 2 ⊕ Fin 3 → Bool := Sum.elim ![true, false] ![true, false, true]
  have h : ∀ x y, col x = col y → x = y ∨ A2A3 x y = 2 := by
    rintro (i | i) (j | j) <;> revert i j <;> decide
  let χ : Bicolouring cs := ⟨col, fun x y hxy => commute_of_two cs (h x y hxy)⟩
  exact ⟨_, inferInstance, inferInstance, cs, χ, rfl, rfl, rfl, _, chooseU_isUChoice χ⟩

theorem a3only_component : IsA3Component A3only id where
  path _ _ := rfl
  off b hb := absurd ⟨b, rfl⟩ hb

theorem eq_of_points3 (cs : CoxeterSystem A3only W) {u v : W}
    (h3 : ∀ i, CoxeterSystem.geometricRepresentation cs u (emV id (eQ i)) =
      CoxeterSystem.geometricRepresentation cs v (emV id (eQ i))) : u = v := by
  apply F16.Glue.geometricRepresentation_injective cs
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  change CoxeterSystem.geometricRepresentation cs u (simpleRoot (id b)) =
    CoxeterSystem.geometricRepresentation cs v (simpleRoot (id b))
  rw [← emV_single (ν := id) b, single_eQ, emV_sub, map_sub, map_sub, h3, h3]

theorem a3only_irreducible : IsIrreducible A3only := by
  refine ⟨⟨0⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨1, fun v => ?_⟩⟩
  fin_cases v
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by decide, Or.inl (by decide)⟩)
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by decide, Or.inl (by decide)⟩)

theorem plantThree : PlantThree := by
  let cs := A3only.toCoxeterSystem
  have hb := block_of_component a3only_component
  haveI : Finite A3only.Group := Finite.of_injective (fun w => pm hb cs w) fun u v h =>
    eq_of_points3 cs fun i => by
      have h' : pm hb cs u = pm hb cs v := h
      rw [pm_spec hb, pm_spec hb, h']
  have h : ∀ x y : Fin 3, colA3 x = colA3 y → x = y ∨ A3only x y = 2 := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  let χ : Bicolouring cs := ⟨colA3, fun x y hxy => commute_of_two cs (h x y hxy)⟩
  have hcm : ∀ w, F1.IsCM (Kfw cs χ Refl.SR w) := fun w =>
    SHFIN.unitProof_SHFIN.2 _ _ _ cs a3only_irreducible χ Refl.SR w
  refine ⟨_, inferInstance, inferInstance, cs, χ, a3only_component, rfl, rfl, rfl, fun h3 => ?_, _,
    chooseU_isUChoice χ, hcm⟩
  obtain ⟨w, -, -, hw⟩ := nonsplitComponent _ _ _ cs χ id a3only_component rfl rfl rfl h3 _ (chooseU_isUChoice χ)
  exact hw (hcm w)

end Exists

end L85Bridge
