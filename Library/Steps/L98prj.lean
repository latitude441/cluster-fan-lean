/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L98d
public import Library.Steps.U93prod

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L98PRJ
open F1 F16 FUSS P1OF L93Core L93Glue L93Arms
open Classical

/-- The nodes whose simple root is orthogonal to the root with coordinates `mk`. -/
def perpNodes {B : Type} [Fintype B] (M : CoxeterMatrix B) (s : B → ℝ) (mk : B → ℕ) : Set B :=
  {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (sv s (fun i => (mk i : ℤ))) = 0}

noncomputable instance perpFintype {B : Type} [Fintype B] (M : CoxeterMatrix B) (s : B → ℝ) (mk : B → ℕ) : Fintype (perpNodes M s mk) := Fintype.ofFinite _

/-- An integral root system of `W` in simple coordinates, with its highest root `mk`. -/
structure RootData {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ) : Prop where
  model : Model cs s Φ
  mem : (fun i => (mk i : ℤ)) ∈ Φ.R
  one : ∀ i, 1 ≤ mk i
  max : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i

/-- **The setting.** `W` has an integral root system of one root length, `mk` is its highest root, and the parabolic system on the nodes orthogonal
to it (one node fewer) has the root system of the same length with highest root `mk'`. -/
structure Setting {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ) (Φ' : Datum (perpNodes M s mk)) (mk' : perpNodes M s mk → ℕ) : Prop where
  root : RootData cs s Φ mk
  length : ∃ s0 : ℝ, ∀ i, s i = s0
  card : Fintype.card (perpNodes M s mk) + 1 = Fintype.card B
  perp : RootData (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk))) (fun i => s i) Φ' mk'

/-- The plane of a root. -/
noncomputable def kerR {B : Type} [Fintype B] (M : CoxeterMatrix B) (s : B → ℝ) (β : B → ℤ) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s β))

def ChainA2 {B : Type} [Fintype B] [DecidableEq B] (Φ : Datum B) (b1 b2 : B → ℤ) : Prop :=
  b1 ∈ Φ.R ∧ b2 ∈ Φ.R ∧ val (Φ.cor b1) b2 = -1

def ChainA3 {B : Type} [Fintype B] [DecidableEq B] (Φ : Datum B) (b1 b2 b3 : B → ℤ) : Prop :=
  (b1 ∈ Φ.R ∧ b2 ∈ Φ.R ∧ b3 ∈ Φ.R) ∧ val (Φ.cor b1) b2 = -1 ∧ val (Φ.cor b2) b3 = -1 ∧ val (Φ.cor b1) b3 = 0

def ChainA4 {B : Type} [Fintype B] [DecidableEq B] (Φ : Datum B) (b1 b2 b3 b4 : B → ℤ) : Prop :=
  (b1 ∈ Φ.R ∧ b2 ∈ Φ.R ∧ b3 ∈ Φ.R ∧ b4 ∈ Φ.R) ∧ (val (Φ.cor b1) b2 = -1 ∧ val (Φ.cor b2) b3 = -1 ∧ val (Φ.cor b3) b4 = -1) ∧
    val (Φ.cor b1) b3 = 0 ∧ val (Φ.cor b1) b4 = 0 ∧ val (Φ.cor b2) b4 = 0

/-- The good numbers: greater than each mark of `θ`, less than one plus the sum of the marks of `θ^⊥`, prime to these marks. -/
noncomputable def good {B K : Type} [Fintype B] [Fintype K] (mk : B → ℕ) (mk' : K → ℕ) : Finset ℕ :=
  (Finset.Ioo (Finset.univ.sup mk) (1 + ∑ i, mk' i)).filter fun t => ∀ i, Nat.Coprime t (mk' i)

/-- **Root systems and the split by the marks of `θ`.** An irreducible system of rank at least five has an integral root system. Its marks are at most two,
or a mark is three or more; then the nodes orthogonal to the highest root make an irreducible system and the setting exists. -/
def CL_ROOT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → 5 ≤ Fintype.card B →
    ∃ (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ), RootData cs s Φ mk ∧ ((∀ i, mk i ≤ 2) ∨ ((∃ i, 3 ≤ mk i) ∧
      F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)) ∧ ∃ Φ' mk', Setting cs s Φ mk Φ' mk'))

/-- they are zeros, together with `1`, for `θ^⊥` and for the flat; `θ^⊥` has two more zeros `a`, `b`, and the last
zero of the flat is `a + b`. No hypothesis on `θ^⊥`. -/
def CL_A2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ) (Φ' : Datum (perpNodes M s mk)) (mk' : perpNodes M s mk → ℕ), Setting cs s Φ mk Φ' mk' →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ [Fintype (F13.restrictMatrix M (perpNodes M s mk)).Group],
    ∀ μ' : Submodule ℝ (perpNodes M s mk →₀ ℝ) → Submodule ℝ (perpNodes M s mk →₀ ℝ) → ℤ,
      P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk))) μ' →
    ∀ b1 b2 : B → ℤ, ChainA2 Φ b1 b2 →
      (P2T1.IsFlat cs (kerR M s b1 ⊓ kerR M s b2) ∧
        Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 : Submodule ℝ (B →₀ ℝ)) + 2 = Fintype.card B) ∧
      (good mk mk').card + 4 = Fintype.card B ∧ ∃ a b : ℕ,
        (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk))) μ' ⊤ t =
          (t - 1) * (t - a) * (t - b) * ∏ q ∈ good mk mk', (t - (q : ℤ))) ∧
        ∀ t : ℤ, P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2) t = (t - 1) * (t - ((a : ℤ) + b)) * ∏ q ∈ good mk mk', (t - (q : ℤ))

/-- Each mark of `θ^⊥` is one: the zeros are `1, 3, …, n - 2` (and then `n = 6`). A mark of `θ^⊥` is two or more:
the flat has the product form, and for a mark of `θ` that is three or more there are `dim - 1` different zeros that are prime to each mark of `θ` (for
such a number the polynomial counts points, so these zeros come from a count of points). -/
def CL_A3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ) (Φ' : Datum (perpNodes M s mk)) (mk' : perpNodes M s mk → ℕ), Setting cs s Φ mk Φ' mk' →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ b1 b2 b3 : B → ℤ, ChainA3 Φ b1 b2 b3 → ∀ X : Submodule ℝ (B →₀ ℝ), X = kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 →
      (P2T1.IsFlat cs X ∧ Module.finrank ℝ X + 3 = Fintype.card B) ∧
      ((∀ i, mk' i = 1) → Fintype.card B = 6 ∧
        ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * ∏ q ∈ Finset.Icc 3 (Fintype.card B - 2), (t - ((q : ℕ) : ℤ))) ∧
      ((∃ i, 2 ≤ mk' i) → (∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ))) ∧
        ((∃ i, 3 ≤ mk i) → ∃ T : Finset ℕ, Module.finrank ℝ X ≤ T.card + 1 ∧ ∀ t ∈ T, (∀ i, Nat.Coprime t (mk i)) ∧ P2T1.chiX cs μ X t = 0))

/-- A mark of `θ^⊥` is three: the zeros are `1, n - 1, n, n + 1` (and then `n = 8`). No mark of `θ^⊥` is three:
the flat has the product form, and for a mark of `θ` that is three or more there are `dim - 1` different zeros that are prime to each mark of `θ` (for
such a number the polynomial counts points, so these zeros come from a count of points). -/
def CL_A4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ) (Φ' : Datum (perpNodes M s mk)) (mk' : perpNodes M s mk → ℕ), Setting cs s Φ mk Φ' mk' →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ b1 b2 b3 b4 : B → ℤ, ChainA4 Φ b1 b2 b3 b4 → ∀ X : Submodule ℝ (B →₀ ℝ), X = kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4 →
      (P2T1.IsFlat cs X ∧ Module.finrank ℝ X + 4 = Fintype.card B) ∧
      ((∃ i, mk' i = 3) → Fintype.card B = 8 ∧
        ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - (Fintype.card B - 1)) * (t - Fintype.card B) * (t - (Fintype.card B + 1))) ∧
      ((∀ i, mk' i ≠ 3) → (∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ))) ∧
        ((∃ i, 3 ≤ mk i) → ∃ T : Finset ℕ, Module.finrank ℝ X ≤ T.card + 1 ∧ ∀ t ∈ T, (∀ i, Nat.Coprime t (mk i)) ∧ P2T1.chiX cs μ X t = 0))

def CL_PLACE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ) (Φ' : Datum (perpNodes M s mk)) (mk' : perpNodes M s mk → ℕ), Setting cs s Φ mk Φ' mk' →
    (∃ i, 3 ≤ mk i) → ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → 3 ≤ Module.finrank ℝ X → Module.finrank ℝ X + 2 ≤ Fintype.card B →
      (∃ T : Finset ℕ, Module.finrank ℝ X ≤ T.card + 1 ∧ ∀ t ∈ T, (∀ i, Nat.Coprime t (mk i)) ∧ P2T1.chiX cs μ X t = 0) ∨
      (Module.finrank ℝ X + 2 = Fintype.card B ∧ ∃ b1 b2, ChainA2 Φ b1 b2 ∧ ∀ t : ℤ, P2T1.chiX cs μ X t = P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2) t) ∨
      (Module.finrank ℝ X + 3 = Fintype.card B ∧ (∀ i, mk' i = 1) ∧ ∃ b1 b2 b3, ChainA3 Φ b1 b2 b3 ∧
        ∀ t : ℤ, P2T1.chiX cs μ X t = P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3) t) ∨
      (Module.finrank ℝ X + 4 = Fintype.card B ∧ (∃ i, mk' i = 3) ∧ ∃ b1 b2 b3 b4, ChainA4 Φ b1 b2 b3 b4 ∧
        ∀ t : ℤ, P2T1.chiX cs μ X t = P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4) t)

/-- **The blocks of a flat and equation (1), with the exponents.** The number of blocks with base flat `X` is `∏ (m h + 1 - b_i)`, for the positive complex
`∏ (m h - 1 - b_i)`; and the two h-polynomials are the sums over the flats with these products as coefficients. -/
def CL_BLOCK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
      (∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ → ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        ((P1BLC.blkF cs χ m ρ (fun Y => Y = X)).ncard : ℤ) = ∏ i, ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b X i : ℤ))) ∧
      (∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' → ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        ((P1BLC.blkP cs χ m ρ' (fun Y => Y = X)).ncard : ℤ) = ∏ i, ((m : ℤ) * (P2L2.hC χ : ℤ) - 1 - (b X i : ℤ))) ∧
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) = ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X),
        Polynomial.C (∏ i, ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b X i : ℤ))) * Polynomial.X ^ Module.finrank ℝ X * P1H12.DesX cs X ∧
      P1OD3.hX (P1T51B.cpfPos cs χ m) (Fintype.card B) = ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X),
        Polynomial.C (∏ i, ((m : ℤ) * (P2L2.hC χ : ℤ) - 1 - (b X i : ℤ))) * Polynomial.X ^ Module.finrank ℝ X * P1H12.DesX cs X

def UNIT_L98PRJ : Prop := L93PROD.UNIT_L93PROD ∧ CL_BLOCK ∧ CL_ROOT ∧ CL_A2 ∧ CL_A3 ∧ CL_A4 ∧ CL_PLACE

end L98PRJ

namespace L93Arms
open Finset
namespace Std
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I} (A : Std E)

/-- The numbers prime to six in their order: `1, 5, 7, 11, 13, ...`. -/
def uu (j : ℕ) : ℕ := 3 * j + 1 + j % 2

/-- One and the numbers `uu j` for `s < j ≤ k + s`. -/
def zs (s k : ℕ) : Finset ℕ := insert 1 ((Finset.Icc (1 + s) (k + s)).image uu)

theorem uu_inj : Function.Injective uu := fun i j h => by unfold uu at h; omega

theorem mem_zs {s k t : ℕ} : t ∈ zs s k ↔ t = 1 ∨ ∃ j, 1 + s ≤ j ∧ j ≤ k + s ∧ uu j = t := by
  simp only [zs, mem_insert, mem_image, mem_Icc, and_assoc]

theorem card_zs (s k : ℕ) : (zs s k).card = k + 1 := by
  rw [zs, card_insert_of_notMem, card_image_of_injective _ uu_inj, Nat.card_Icc]
  · omega
  · simp only [mem_image, mem_Icc, not_exists, not_and]
    intro j h1 h2; unfold uu at h2; omega

/-- The members of `zs` are good when the greatest one is below the bound. -/
theorem good_zs {d k : ℕ} (h3 : 3 ≤ d) (hk : k + A.s ≤ 7)
    (hb : uu (k + A.s) + (3 - A.s - A.b) < 2 * (d + 1) ∨ uu (k + A.s) + 9 < 3 * (d + 1) + 3 * A.s + 2 * A.b ∨
      uu (k + A.s) + 16 < 4 * (d + 1) + 5 * A.s + 2 * A.b) : ∀ t ∈ zs A.s k, Good E d t := by
  have hs := A.hsb; have hb' := A.hb
  intro t ht
  have h1 : 1 ≤ t ∧ ¬ 2 ∣ t ∧ ¬ 3 ∣ t ∧ (A.s = 1 → ¬ 5 ∣ t) ∧ (t = 1 ∨ t ≤ uu (k + A.s)) := by
    rcases mem_zs.mp ht with rfl | ⟨j, h1, h2, rfl⟩
    · exact ⟨le_rfl, by omega, by omega, fun _ => by omega, Or.inl rfl⟩
    · unfold uu
      refine ⟨by omega, by omega, by omega, fun h5 h6 => ?_, Or.inr (by omega)⟩
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
      · obtain ⟨c, hc⟩ := h6; have : i ≤ 3 := by omega
        have : 6 * i + 1 = 5 * c := by omega
        omega
      · obtain ⟨c, hc⟩ := h6; have : i ≤ 3 := by omega
        have : 6 * i + 5 = 5 * c := by omega
        omega
  obtain ⟨h1, h2, h4, h5, h6⟩ := h1
  refine ⟨h1, A.coprime h2 h4 h5, fun S hS => ?_⟩
  obtain ⟨g1, g2, g3⟩ := A.sum_low S
  have g4 : ((d : ℤ) + 1) ≤ S.card := by exact_mod_cast hS
  rcases h6 with rfl | h6
  · push_cast; omega
  · rcases hb with h | h | h <;> omega

/-- **Enough zeros, one formula.** For `3 ≤ d ≤ n - 2` the set `zs` holds `d - 1` good integers, except at `d = 3` with `s = b = 0` and at
`d = 4 + b - s`; there it holds `d - 2`, and the next number prime to six is `uu (d - 2 + s)`. -/
theorem enough_all {d : ℕ} (h3 : 3 ≤ d) (hd : d ≤ 4 + A.s + A.b) :
    (∃ T : Finset ℕ, d ≤ T.card + 1 ∧ ∀ t ∈ T, Good E d t) ∨
    (((A.s = 0 ∧ A.b = 0 ∧ d = 3) ∨ d + A.s = 4 + A.b) ∧
      ∃ T : Finset ℕ, d = T.card + 2 ∧ (∀ t ∈ T, Good E d t) ∧ ∀ t ∈ T, t < uu (d - 2 + A.s)) := by
  have hs := A.hsb; have hb := A.hb
  by_cases hp : (A.s = 0 ∧ A.b = 0 ∧ d = 3) ∨ d + A.s = 4 + A.b
  · right
    refine ⟨hp, zs A.s (d - 3), by rw [card_zs]; omega, A.good_zs h3 (by omega) (by unfold uu; omega), fun t ht => ?_⟩
    rcases mem_zs.mp ht with rfl | ⟨j, h1, h2, rfl⟩ <;> unfold uu <;> omega
  · left
    exact ⟨zs A.s (d - 2), by rw [card_zs]; omega, A.good_zs h3 (by omega) (by unfold uu; omega)⟩

end Std
end L93Arms

namespace L98PRJ
open F1 F16 L93Core L93Glue L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

section chains
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include A in
/-- **The short places.** At a short dimension the value at the next number prime to six is zero, or the flat has the polynomial of the
standard flat of a chain of `r` nodes. -/
theorem short_chain {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hr : (A.s = 0 ∧ A.b = 0 ∧ Module.finrank ℝ X = 3) ∨ Module.finrank ℝ X + A.s = 4 + A.b)
    (hne : P2T1.chiX cs μ X ((Std.uu (Module.finrank ℝ X - 2 + A.s) : ℕ) : ℤ) ≠ 0) :
    ∃ (N : Finset B), (∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x) ∧
      ((A.s = 0 ∧ Module.finrank ℝ X = 4 + A.b ∧ ∃ v : Fin 2 → B, Ch Φ 2 v N) ∨
       (A.s = 0 ∧ A.b = 0 ∧ Module.finrank ℝ X = 3 ∧ ∃ v : Fin 3 → B, Ch Φ 3 v N) ∨
       (A.s = 1 ∧ Module.finrank ℝ X + A.s = 4 + A.b ∧ ∃ v : Fin 4 → B, Ch Φ 4 v N)) := by
  have hsb := A.hsb; have hb := A.hb
  have sy := (ext m I h h2 hm hmp hmax).symm
  have dg := (ext m I h h2 hm hmp hmax).diag
  rcases hr with ⟨hs, hb0, hd⟩ | hd
  · -- three nodes
    have ht : ((Std.uu (Module.finrank ℝ X - 2 + A.s) : ℕ) : ℤ) = 5 := by rw [hd, hs]; rfl
    rw [ht] at hne
    obtain ⟨_, _, N, ⟨a, hN⟩, _, k5⟩ := ratio5 m I h h2 hm hmp hmax A hs hb0 hμ hX hd hne
    refine ⟨N, k5, Or.inr (Or.inl ⟨hs, hb0, hd, ?_⟩)⟩
    obtain ⟨b, b', hbb, had⟩ : ∃ b b' : Fin 3, b ≠ b' ∧ ∀ e, e ≠ a ↔ e = b ∨ e = b' := by
      clear hN; revert a; decide
    have c1 := A.adjc b; have c2 := A.adjc b'
    have c3 := A.nadj' hbb 1 1 le_rfl (by have := A.hp b; omega) le_rfl (by have := A.hp b'; omega)
    have c1' := (sy A.c (A.y b 1)).trans c1; have c2' := (sy A.c (A.y b' 1)).trans c2; have c3' := (sy (A.y b' 1) (A.y b 1)).trans c3
    refine chain_of m I h h2 hm hmp hmax ![A.y b 1, A.c, A.y b' 1] (fun k => ?_) (fun i j => ?_)
    · refine (hN k).trans (Iff.trans ?_ (show A.y b 1 = k ∨ A.c = k ∨ A.y b' 1 = k ↔ _ by rw [Fin.exists_fin_succ, Fin.exists_fin_two]; rfl))
      constructor
      · rintro (e | ⟨e, he, h4⟩)
        · exact Or.inr (Or.inl e.symm)
        · rcases (had e).mp he with rfl | rfl
          exacts [Or.inl h4.symm, Or.inr (Or.inr h4.symm)]
      · rintro (e | e | e)
        exacts [Or.inr ⟨b, (had b).mpr (Or.inl rfl), e.symm⟩, Or.inl e.symm, Or.inr ⟨b', (had b').mpr (Or.inr rfl), e.symm⟩]
    · fin_cases i <;> fin_cases j <;> simp [U93Pat.C, dg, c1, c2, c3, c1', c2', c3']
  · have ht : Std.uu (Module.finrank ℝ X - 2 + A.s) = 7 + 4 * A.b := by unfold Std.uu; omega
    rw [ht] at hne
    have : NeZero (7 + 4 * A.b) := ⟨by omega⟩
    obtain ⟨_, _, N, k3, _, k5⟩ := ratio m I h h2 hm hmp hmax A (t := 7 + 4 * A.b) (by push_cast; ring) hμ hX hd hne
    refine ⟨N, k5, ?_⟩
    rcases k3 with ⟨hs, hN⟩ | ⟨hs, a, _, hN⟩
    · -- four nodes: the marks at least four
      refine Or.inr (Or.inr ⟨hs, hd, ?_⟩)
      have c0 := A.adjc 0
      have c1 : (ext m I h h2 hm hmp hmax).C (A.y 0 2) (A.y 0 1) = -1 := A.adj 0 2 (by omega) (by have := A.p0; omega)
      have c2 := A.adjc 1
      have n0 := A.nadjc 0 2 (by omega) (by have := A.p0; omega)
      have n1 := A.nadj' (show (0 : Fin 3) ≠ 1 by decide) 1 1 le_rfl (by have := A.p0; omega) le_rfl (by have := A.p1; omega)
      have n2 := A.nadj' (show (0 : Fin 3) ≠ 1 by decide) 2 1 (by omega) (by have := A.p0; omega) le_rfl (by have := A.p1; omega)
      have c0' := (sy _ _).trans c0; have c1' := (sy _ _).trans c1; have c2' := (sy _ _).trans c2
      have n0' := (sy _ _).trans n0; have n1' := (sy _ _).trans n1; have n2' := (sy _ _).trans n2
      have hM : (ext m I h h2 hm hmp hmax).mu A.c = 5 + A.b := by rw [A.M, hs]; push_cast; ring
      refine chain_of m I h h2 hm hmp hmax ![A.y 0 2, A.y 0 1, A.c, A.y 1 1] (fun k => ?_) (fun i j => ?_)
      · rw [show (k ∈ hat N) ↔ _ from hN k, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]
        have q1 := A.q1; have q2 := A.q2; have q0 := A.q0
        have p0 := A.p0; have p1 := A.p1; have p2 := A.p2
        have hb1 : A.b = 1 := by omega
        rw [hs] at q1 q2; rw [hb1] at q2 hM
        constructor
        · intro hi
          by_cases hic : k = A.c
          · exact Or.inr (Or.inr (Or.inl hic.symm))
          obtain ⟨a, l, g1, g2, rfl⟩ := A.cover k hic
          have hmk := A.mark a l g2
          rw [hmk, hM] at hi
          have f3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
          rcases f3 with rfl | rfl | rfl
          · rw [q0] at hi
            have : l = 1 ∨ l = 2 := by omega
            rcases this with rfl | rfl
            exacts [Or.inr (Or.inl rfl), Or.inl rfl]
          · rw [q1] at hi
            have : l = 1 := by push_cast at hi; omega
            subst this; exact Or.inr (Or.inr (Or.inr rfl))
          · rw [q2] at hi; push_cast at hi; omega
        · rintro (rfl | rfl | rfl | rfl)
          · rw [A.mark 0 2 (by omega), hM, q0]; norm_num
          · rw [A.mark 0 1 (by omega), hM, q0]; norm_num
          · rw [hM]; norm_num
          · rw [A.mark 1 1 (by omega), hM, q1]; norm_num
      · fin_cases i <;> fin_cases j <;> simp [U93Pat.C, dg, c0, c1, c2, n0, n1, n2, c0', c1', c2', n0', n1', n2']
    · -- two nodes
      refine Or.inl ⟨hs, by omega, ?_⟩
      have c1 := A.adjc a
      have c1' := (sy A.c (A.y a 1)).trans c1
      refine chain_of m I h h2 hm hmp hmax ![A.y a 1, A.c] (fun k => ?_) (fun i j => ?_)
      · rw [show (k ∈ hat N) ↔ _ from hN k, Fin.exists_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [or_comm, eq_comm, @eq_comm _ k A.c]
      · fin_cases i <;> fin_cases j <;> simp [U93Pat.C, dg, c1, c1']

omit h h2 hm hmp hmax A I in
include m in
/-- The standard flat of a chain, by its nodes. -/
theorem mem_chain {N : Finset B} {r : ℕ} {v : Fin r → B} (c : Ch Φ r v N) (x : B →₀ ℝ) :
    x ∈ Λ N ↔ ∀ a, Bf (sv s (Pi.single (v a) 1)) x = 0 := by
  rw [mem_std m (mk := fun _ => 1)]
  constructor
  · intro hx a
    exact hx (some (v a)) (mem_hat.mpr ⟨v a, (c.hN _).mpr ⟨a, rfl⟩, rfl⟩)
  · intro hx k hk
    obtain ⟨j, hj, rfl⟩ := mem_hat.mp hk
    obtain ⟨a, rfl⟩ := (c.hN j).mp hj
    exact hx a

end chains
end L98PRJ

namespace L98PRJ
open F1 F16 L93Core L93Glue L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

omit [Fintype W] [DecidableEq W] in
theorem rescale {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {c : ℝ} (hc : 0 < c) : Model cs (fun i => c * s i) Φ := by
  have e : ∀ x : B → ℤ, sv (fun i => c * s i) x = c • sv s x := by
    intro x; ext j; rw [sv_apply, Finsupp.smul_apply, sv_apply, smul_eq_mul]; ring
  refine ⟨fun i => mul_pos hc (m.pos i), fun x => ?_, fun x hx => ?_, fun w i => ?_⟩
  · rw [m.mem x]
    refine exists_congr fun w => exists_congr fun i => ?_
    rw [e, mul_smul]
    exact ⟨fun h => by rw [h], fun h => smul_right_injective _ hc.ne' h⟩
  · obtain ⟨w, i, h1, h2⟩ := m.cor x hx
    refine ⟨w, i, by rw [e, h1, mul_smul], fun d => ?_⟩
    rw [e, map_smul, smul_eq_mul]
    have := h2 d
    linear_combination c * this
  · obtain ⟨x, hx⟩ := m.act w i
    exact ⟨x, by rw [e, hx, mul_smul, map_smul, map_smul, map_smul]⟩

omit [Fintype W] [DecidableEq W] in
theorem const_of_sl {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) (h : SL M s Φ) : ∃ s0 : ℝ, 0 < s0 ∧ ∀ i, s i = s0 := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨Real.sqrt (2 * L), Real.sqrt_pos.mpr (by linarith), fun i => ?_⟩
  have h1 := h _ (Φ.simple_mem i)
  unfold qf at h1
  rw [sv_single, map_smul, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [← h1, Real.sqrt_mul_self (m.pos i).le]

section perp
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) {s0 : ℝ} (h0 : ∀ i, s i = s0)

include A in
/-- One simple root is not orthogonal to the highest root: the node next to the added node. -/
theorem one_node : ∃ i₁ : B, A.y 0 (A.p 0 - 2) = some i₁ ∧
    ∀ k : B, val (Φ.cor (fun i => (mk i : ℤ))) (Pi.single k 1) = if k = i₁ then 1 else 0 := by
  have hp0 : 3 ≤ A.p 0 := by have := A.p0; omega
  have ho : (none : Option B) = A.y 0 (A.p 0 - 1) := A.ho
  have hno : ∀ k : Option B, k ∈ (ext m I h h2 hm hmp hmax).N none ↔ k = A.y 0 (A.p 0 - 2) := by
    intro k
    have h3 := A.Ny 0 (A.p 0 - 1) (by omega) (by omega) k
    rw [← ho] at h3
    rw [h3, show A.p 0 - 1 - 1 = A.p 0 - 2 by omega]
    exact ⟨fun h4 => h4.elim id fun h4 => by omega, Or.inl⟩
  obtain ⟨i₁, hi₁⟩ := Option.ne_none_iff_exists'.mp (y_none m I h h2 hm hmp hmax A 0 (A.p 0 - 2) (by omega) (Or.inr (by omega)))
  refine ⟨i₁, hi₁, fun k => ?_⟩
  have hCo : val (Φ.cor (fun i => (mk i : ℤ))) (Pi.single k 1) = - (ext m I h h2 hm hmp hmax).C none (some k) := by
    change _ = - val (Φ.cor (-(fun i => (mk i : ℤ)))) (Pi.single k 1)
    rw [pr_neg_left m h hm, neg_neg]
  rw [hCo]
  split_ifs with hk
  · have : (some k) ∈ (ext m I h h2 hm hmp hmax).N none := (hno _).mpr (by rw [hi₁, hk])
    rw [Ext.mem_N _ |>.mp this]; norm_num
  · rcases (ext m I h h2 hm hmp hmax).off none (some k) (by simp) with h4 | h4
    · rw [h4]; norm_num
    · exact absurd (Option.some_inj.mp (((hno _).mp ((Ext.mem_N _).mpr h4)).trans hi₁)) hk

include m h0 hm in
theorem mem_perp {i₁ : B} (h1 : ∀ k : B, val (Φ.cor (fun i => (mk i : ℤ))) (Pi.single k 1) = if k = i₁ then 1 else 0) (k : B) :
    k ∈ perpNodes M s mk ↔ k ≠ i₁ := by
  have hB : Nonempty B := ⟨k⟩
  have e := L98P.pr_zero m h0 hm (Pi.single k 1)
  rw [h1, sv_single, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (m.pos k).ne', F16.Glue.geometricForm_comm] at e
  change Bf (α k) _ = 0 ↔ _
  rw [← e]
  split_ifs with hk <;> simp [hk]

include m h0 in
theorem adj_of {k l : B} (hkl : val (Φ.cor (Pi.single k 1)) (Pi.single l 1) = -1) : k ≠ l ∧ M k l ≠ 2 := by
  constructor
  · rintro rfl
    have := Φ.cor_self _ (Φ.simple_mem k); omega
  · intro h2
    have h3 := L98P.pr_form m h0 (Φ.simple_mem k) (Pi.single l 1)
    rw [hkl, sv_single, sv_single, map_smul, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, h2] at h3
    have h4 : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by push_cast; exact Real.cos_pi_div_two
    have hB : Nonempty B := ⟨k⟩
    have := pow_pos (L98P.s0_pos m h0) 2
    rw [h4] at h3; norm_num at h3
    exact this.ne' (by rw [h3]; norm_num)

include A h0 in
/-- **The nodes orthogonal to the highest root**: all but one, and they are connected. -/
theorem perp_nodes : Fintype.card (perpNodes M s mk) + 1 = Fintype.card B ∧ F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)) := by
  obtain ⟨i₁, hi₁, h1⟩ := one_node m I h h2 hm hmp hmax A
  have hK := mem_perp m hm h0 h1
  have hp0 : 3 ≤ A.p 0 := by have := A.p0; omega
  have ho : (none : Option B) = A.y 0 (A.p 0 - 1) := A.ho
  have hyn := fun a j hj hh => y_none m I h h2 hm hmp hmax A a j hj hh
  constructor
  · have e1 : Fintype.card (perpNodes M s mk) = Fintype.card {x // x ≠ i₁} := Fintype.card_congr (Equiv.subtypeEquivRight hK)
    rw [e1, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  · obtain ⟨c₀, hc₀⟩ : ∃ c₀, A.c = some c₀ := by
      have := hyn 0 0 (by omega) (Or.inr (by omega)); rw [A.y0] at this
      exact Option.ne_none_iff_exists'.mp this
    have hperp : ∀ a j, j < A.p a → (a ≠ 0 ∨ j + 2 < A.p 0) → ∀ k, A.y a j = some k → k ∈ perpNodes M s mk := by
      intro a j hj hh k hk
      rw [hK]
      intro hki
      rw [hki, ← hi₁] at hk
      by_cases h3 : 1 ≤ j
      · obtain ⟨h4, h5⟩ := A.inj a j 0 (A.p 0 - 2) h3 hj (by omega) (by omega) hk
        rcases hh with hh | hh
        · exact hh h4
        · omega
      · have : j = 0 := by omega
        rw [this, A.y0] at hk
        exact A.ne 0 (A.p 0 - 2) (by omega) (by omega) hk.symm
    have hcK : c₀ ∈ perpNodes M s mk := hperp 0 0 (by omega) (Or.inr (by omega)) c₀ (by rw [A.y0, hc₀])
    have hone : ∀ a j (hj : j < A.p a) (hh : a ≠ 0 ∨ j + 2 < A.p 0) (k : B) (hk : A.y a j = some k),
        (F16.coxeterGraph (F13.restrictMatrix M (perpNodes M s mk))).Reachable ⟨k, hperp a j hj hh k hk⟩ ⟨c₀, hcK⟩ := by
      intro a j
      induction j with
      | zero =>
        intro _ _ k hk
        rw [A.y0, hc₀, Option.some_inj] at hk; subst hk; exact SimpleGraph.Reachable.refl _
      | succ j ih =>
        intro h3 h4 k hk
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (hyn a j (by omega) (by omega))
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (by omega) (by omega) l hl)
        have h5 := A.adj a (j + 1) (by omega) h3
        rw [Nat.add_sub_cancel, hk, hl] at h5
        obtain ⟨h6, h7⟩ := adj_of m h0 h5
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => h6 (congrArg Subtype.val e), Or.inl h7⟩
    have hall : ∀ k : perpNodes M s mk, (F16.coxeterGraph (F13.restrictMatrix M (perpNodes M s mk))).Reachable k ⟨c₀, hcK⟩ := by
      rintro ⟨k, hk⟩
      by_cases h3 : some k = A.c
      · rw [hc₀, Option.some_inj] at h3; subst h3; exact SimpleGraph.Reachable.refl _
      · obtain ⟨a, j, h4, h5, h6⟩ := A.cover (some k) h3
        refine hone a j h5 ?_ k h6
        by_contra hc
        push Not at hc
        obtain ⟨rfl, h7⟩ := hc
        have h8 : j = A.p 0 - 2 ∨ j = A.p 0 - 1 := by omega
        rcases h8 with h8 | h8
        · rw [h8, hi₁, Option.some_inj] at h6; exact (hK k).mp hk h6.symm
        · rw [h8, ← ho] at h6; exact absurd h6 (by simp)
    have : Nonempty (perpNodes M s mk) := ⟨⟨c₀, hcK⟩⟩
    exact ⟨inferInstance, ⟨fun x y => (hall x).trans (hall y).symm⟩⟩

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
include cs in
theorem pos_label (i j : B) : M i j ≠ 0 := by
  intro h
  have hp := orderOf_pos (cs.simple i * cs.simple j)
  rw [F16.Glue.orderOf_simple_mul_simple, h] at hp
  exact lt_irrefl _ hp

end perp

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
theorem finite_perp (cs : CoxeterSystem M W) (K : Set B) : Finite (F13.restrictMatrix M K).Group := Finite.of_injective _ (F13.Para.psi_injective cs K)

end L98PRJ

namespace L103UNIF
open L93Arms

theorem centre_le {M x y : ℤ} {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : (p : ℤ) * x = M) (h2 : (r : ℤ) * y = M)
    (hs : 1 + x + y = M) : M ≤ 6 := by
  have key : ∀ {x y : ℤ} {p r : ℕ}, 2 ≤ p → 2 ≤ r → 1 ≤ x → 1 ≤ y → (p : ℤ) * x = M → (r : ℤ) * y = M → 1 + x + y = M → x ≤ y → M ≤ 6 := by
    intro x y p r hp hr hx hy h1 h2 hs hxy
    have a1 : 2 * y ≤ M := by rw [← h2]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by omega)
    have a2 : 3 * x ≤ M := by
      rcases Nat.eq_or_lt_of_le hp with h | h
      · subst h; push_cast at h1; omega
      · rw [← h1]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by omega)
    omega
  rcases le_total x y with h | h
  · exact key hp hr hx hy h1 h2 hs h
  · exact key hr hp hy hx h2 h1 (by omega) h

theorem ext_le_six {I : Type} [Fintype I] [DecidableEq I] (E : Ext I) (i : I) : E.mu i ≤ 6 := by
  by_cases h3 : ∃ i, 3 ≤ E.mu i
  · obtain ⟨A⟩ := exists_arms E h3
    obtain ⟨a, ha, -⟩ := A.o_end h3
    have hs := A.sum
    have hM : E.mu A.c ≤ 6 := by
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha
      · exact centre_le (A.hp 1) (A.hp 2) (A.hq 1) (A.hq 2) (A.end_ 1) (A.end_ 2) (by omega)
      · exact centre_le (A.hp 0) (A.hp 2) (A.hq 0) (A.hq 2) (A.end_ 0) (A.end_ 2) (by omega)
      · exact centre_le (A.hp 0) (A.hp 1) (A.hq 0) (A.hq 1) (A.end_ 0) (A.end_ 1) (by omega)
    by_cases h : i = A.c
    · rw [h]; exact hM
    · obtain ⟨b, k, h1, h4, rfl⟩ := A.cover i h
      have h6 := A.mark b k h4
      have h7 := A.hq b
      have h8 : 0 ≤ (k : ℤ) * A.q b := by positivity
      omega
  · push Not at h3
    have := h3 i; omega

end L103UNIF

/-! ## Part 1: Three arms, with the lengths as variables -/

namespace L103UNIFB
open Finset L93Arms

section arms
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I}

/-- Arms in order: the added node ends arm 0, which has step one, and the step of arm 1 is at most that of arm 2. The arm lengths stay free. -/
structure Ord (A : Arms E) : Prop where
  q0 : A.q 0 = 1
  le : A.q 1 ≤ A.q 2
  ho : E.o = A.y 0 (A.p 0 - 1)

theorem exists_ord (h3 : ∃ i, 3 ≤ E.mu i) : ∃ A : Arms E, Ord A := by
  obtain ⟨A⟩ := exists_arms E h3
  obtain ⟨a, ha, ho⟩ := A.o_end h3
  obtain ⟨σ, h0, h12⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ A.q (σ 1) ≤ A.q (σ 2) := by
    let τ := Equiv.swap (0 : Fin 3) a
    rcases le_total (A.q (τ 1)) (A.q (τ 2)) with h | h
    · exact ⟨τ, by simp [τ], h⟩
    · refine ⟨(Equiv.swap 1 2).trans τ, ?_, ?_⟩
      · have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        rw [Equiv.trans_apply, h0]; simp [τ]
      · have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
        have h2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
        rw [Equiv.trans_apply, Equiv.trans_apply, h1, h2]; exact h
  exact ⟨A.perm σ, ⟨by change A.q (σ 0) = 1; rw [h0, ha], h12, by change E.o = A.y (σ 0) (A.p (σ 0) - 1); rw [h0]; exact ho⟩⟩

variable {A : Arms E} (O : Ord A)
include O

/-- The numbers of the arms: `M = 1 + x + y`, `1 ≤ x ≤ y ≤ x + 1`, arm 0 has length `M`. -/
theorem Ord.num : (A.p 0 : ℤ) = E.mu A.c ∧ E.mu A.c = 1 + A.q 1 + A.q 2 ∧ 1 ≤ A.q 1 ∧ A.q 2 ≤ A.q 1 + 1 := by
  have h0 := A.end_ 0; have h2 := A.end_ 2; have hs := A.sum; have q1 := A.hq 1; have q2 := A.hq 2; have p2 := A.hp 2
  rw [O.q0, mul_one] at h0
  rw [O.q0] at hs
  have h3 : 2 * A.q 2 ≤ E.mu A.c := by
    rw [← h2]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast p2) (by omega)
  exact ⟨h0, hs.symm, q1, by omega⟩

/-- The greatest mark is even, or it is three and all steps are one. -/
theorem Ord.parity : Even (E.mu A.c) ∨ (E.mu A.c = 3 ∧ A.q 1 = 1 ∧ A.q 2 = 1) := by
  obtain ⟨-, hs, h1, h2⟩ := O.num
  by_cases h : Even (E.mu A.c)
  · exact Or.inl h
  right
  have h3 : ∀ a, 1 ≤ A.q a → 3 * A.q a ≤ E.mu A.c := by
    intro a ha
    have e := A.end_ a
    have hp : A.p a ≠ 2 := fun hp => h (by rw [← e, hp]; exact (even_two.mul_right _))
    have := A.hp a
    rw [← e]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 ≤ A.p a)) (by omega)
  have := h3 1 h1; have := h3 2 (by omega)
  omega

omit O in
theorem mark_le (i : I) : E.mu i ≤ E.mu A.c := by
  by_cases h : i = A.c
  · rw [h]
  · obtain ⟨a, k, h1, h4, rfl⟩ := A.cover i h
    have := A.mark a k h4; have := A.hq a
    have : 0 ≤ (k : ℤ) * A.q a := by positivity
    omega

omit O in
/-- The small marks on one arm: only the two nodes at its end can have a mark below three. -/
theorem arm_def (k : ℤ) (hk : k ≤ 3) (a : Fin 3) :
    ∑ j ∈ Ico 1 (A.p a), max (k - E.mu (A.y a j)) 0 ≤ max (k - A.q a) 0 + max (k - 2 * A.q a) 0 := by
  have hq := A.hq a
  have e1 : ∑ j ∈ Ico 1 (A.p a), max (k - E.mu (A.y a j)) 0 = ∑ j ∈ Ico 1 (A.p a), max (k - ((A.p a - j : ℕ) : ℤ) * A.q a) 0 := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    rw [A.mark a j h2, ← A.end_ a, Nat.cast_sub h2.le]; congr 2; ring
  rw [e1, Finset.sum_Ico_reflect (fun j => max (k - (j : ℤ) * A.q a) 0) 1 (Nat.le_succ _)]
  rw [show A.p a + 1 - A.p a = 1 by omega, show A.p a + 1 - 1 = A.p a by omega]
  calc _ ≤ ∑ j ∈ Ico 1 (A.p a + 3), max (k - (j : ℤ) * A.q a) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega)) (fun _ _ _ => le_max_right _ _)
    _ = _ := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_zero (fun j hj => ?_)]
        · push_cast; ring_nf
        · have h1 := (Finset.mem_Ico.mp hj).1
          refine max_eq_right ?_
          have : (3 : ℤ) * 1 ≤ (j : ℤ) * A.q a := mul_le_mul (by exact_mod_cast h1) hq (by norm_num) (by positivity)
          omega

/-- **Four marks.** Four or more nodes have marks of sum at least `M + 2`. -/
theorem Ord.four (h6 : E.mu A.c ≤ 6) (T : Finset I) (hT : 4 ≤ T.card) : E.mu A.c + 2 ≤ ∑ i ∈ T, E.mu i := by
  obtain ⟨-, hs, h1, h2⟩ := O.num
  have hle := O.le
  have key : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → 4 * k - ((max (k - 1) 0 + max (k - 2) 0) + (max (k - A.q 1) 0 + max (k - 2 * A.q 1) 0) +
      (max (k - A.q 2) 0 + max (k - 2 * A.q 2) 0)) ≤ ∑ i ∈ T, E.mu i := by
    intro k h0 hk
    have e1 := Std.sum_ge E.mu T k
    have e2 := A.sum_nodes (fun i => max (k - E.mu i) 0)
    rw [Fin.sum_univ_three, max_eq_right (by omega : k - E.mu A.c ≤ 0), zero_add] at e2
    have d0 := arm_def (A := A) k hk 0; have d1 := arm_def (A := A) k hk 1; have d2 := arm_def (A := A) k hk 2
    rw [O.q0] at d0
    have hc : k * 4 ≤ k * (T.card : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hT) h0
    rw [e2] at e1
    norm_num at d0
    linarith
  have k2 := key 2 (by norm_num) (by norm_num)
  have k3 := key 3 (by norm_num) (by norm_num)
  omega

omit O in
/-- The number of the nodes is at least seven. -/
theorem card_ge (A : Arms E) : 7 ≤ Fintype.card I := by
  have hc := A.card_nodes
  have hM : 0 < E.mu A.c := E.pos _
  have amgm : ∀ a b : Fin 3, 2 * E.mu A.c ≤ (A.p a : ℤ) * A.q b + (A.p b : ℤ) * A.q a := by
    intro a b
    have ea := A.end_ a; have eb := A.end_ b
    have h : ((A.p a : ℤ) * A.q b) * ((A.p b : ℤ) * A.q a) = E.mu A.c * E.mu A.c := by rw [← ea]; nth_rw 2 [ea]; rw [← eb]; ring
    have qa := A.hq a; have qb := A.hq b
    have u : 0 ≤ (A.p a : ℤ) * A.q b := by positivity
    have v : 0 ≤ (A.p b : ℤ) * A.q a := by positivity
    nlinarith [sq_nonneg ((A.p a : ℤ) * A.q b - (A.p b : ℤ) * A.q a)]
  have h01 := amgm 0 1; have h02 := amgm 0 2; have h12 := amgm 1 2
  have e0 := A.end_ 0; have e1 := A.end_ 1; have e2 := A.end_ 2; have hs := A.sum
  have h : 9 * E.mu A.c ≤ ((A.p 0 : ℤ) + A.p 1 + A.p 2) * E.mu A.c := by
    nth_rw 2 [← hs]; linarith
  have := le_of_mul_le_mul_right h hM
  omega

/-- **The number `M + 1`.** If the greatest mark `M` is even, then `M + 1` is prime to each mark and smaller than each sum of four marks. -/
theorem Ord.good (h6 : E.mu A.c ≤ 6) (he : Even (E.mu A.c)) {d : ℕ} (hd : 3 ≤ d) : Std.Good E d (E.mu A.c + 1).toNat := by
  obtain ⟨-, hs, h1, h2⟩ := O.num
  have hle := O.le
  have ht : ((E.mu A.c + 1).toNat : ℤ) = E.mu A.c + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨by omega, fun i => ?_, fun S hS => ?_⟩
  · rw [ht]
    have g1 := mark_le (A := A) i; have g2 := E.pos i
    generalize E.mu i = u at g1 g2 ⊢
    generalize E.mu A.c = v at g1 h6 he hs ⊢
    obtain ⟨w, rfl⟩ := he
    have : w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl
    all_goals
      rw [Int.isCoprime_iff_gcd_eq_one]
      norm_num at g1
      interval_cases u <;> decide
  · rw [ht]; have := O.four h6 S (by omega); omega

end arms
end L103UNIFB

/-! ## Part 2: The setting of the highest root and `exists_root` -/

namespace L103UNIFB
open F1 F16 L93Core L93Glue L93Arms L98PRJ
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

section perp
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {A : Arms (ext m I h h2 hm hmp hmax)} (O : Ord A) {s0 : ℝ} (h0 : ∀ i, s i = s0)

include O in
theorem p0_ge : 3 ≤ A.p 0 := by
  obtain ⟨h1, h3, h4, h5⟩ := O.num
  have := O.le
  omega

include O in
/-- Only the end of arm 0 is the added node. -/
theorem y_none' (a : Fin 3) (j : ℕ) (hj : j < A.p a) (hh : a ≠ 0 ∨ j + 1 < A.p 0) : A.y a j ≠ none := by
  intro he
  have ho : none = A.y 0 (A.p 0 - 1) := O.ho
  have := A.hp 0
  rw [ho] at he
  by_cases h1 : 1 ≤ j
  · obtain ⟨h3, h4⟩ := A.inj a j 0 (A.p 0 - 1) h1 hj (by omega) (by omega) he
    rcases hh with hh | hh
    · exact hh h3
    · omega
  · have h3 : j = 0 := by omega
    rw [h3, A.y0] at he
    exact A.ne 0 (A.p 0 - 1) (by omega) (by omega) he.symm

include O in
/-- One simple root is not orthogonal to the highest root: the node next to the added node. -/
theorem one_node' : ∃ i₁ : B, A.y 0 (A.p 0 - 2) = some i₁ ∧
    ∀ k : B, val (Φ.cor (fun i => (mk i : ℤ))) (Pi.single k 1) = if k = i₁ then 1 else 0 := by
  have hp0 := p0_ge m I h h2 hm hmp hmax O
  have ho : (none : Option B) = A.y 0 (A.p 0 - 1) := O.ho
  have hno : ∀ k : Option B, k ∈ (ext m I h h2 hm hmp hmax).N none ↔ k = A.y 0 (A.p 0 - 2) := by
    intro k
    have h3 := A.Ny 0 (A.p 0 - 1) (by omega) (by omega) k
    rw [← ho] at h3
    rw [h3, show A.p 0 - 1 - 1 = A.p 0 - 2 by omega]
    exact ⟨fun h4 => h4.elim id fun h4 => by omega, Or.inl⟩
  obtain ⟨i₁, hi₁⟩ := Option.ne_none_iff_exists'.mp (y_none' m I h h2 hm hmp hmax O 0 (A.p 0 - 2) (by omega) (Or.inr (by omega)))
  refine ⟨i₁, hi₁, fun k => ?_⟩
  have hCo : val (Φ.cor (fun i => (mk i : ℤ))) (Pi.single k 1) = - (ext m I h h2 hm hmp hmax).C none (some k) := by
    change _ = - val (Φ.cor (-(fun i => (mk i : ℤ)))) (Pi.single k 1)
    rw [pr_neg_left m h hm, neg_neg]
  rw [hCo]
  split_ifs with hk
  · have : (some k) ∈ (ext m I h h2 hm hmp hmax).N none := (hno _).mpr (by rw [hi₁, hk])
    rw [Ext.mem_N _ |>.mp this]; norm_num
  · rcases (ext m I h h2 hm hmp hmax).off none (some k) (by simp) with h4 | h4
    · rw [h4]; norm_num
    · exact absurd (Option.some_inj.mp (((hno _).mp ((Ext.mem_N _).mpr h4)).trans hi₁)) hk

include O h0 in
/-- **The nodes orthogonal to the highest root**: all but one, and they are connected. The arm lengths are free. -/
theorem perp_nodes' : Fintype.card (perpNodes M s mk) + 1 = Fintype.card B ∧ F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)) := by
  obtain ⟨i₁, hi₁, h1⟩ := one_node' m I h h2 hm hmp hmax O
  have hK := mem_perp m hm h0 h1
  have hp0 := p0_ge m I h h2 hm hmp hmax O
  have ho : (none : Option B) = A.y 0 (A.p 0 - 1) := O.ho
  have hyn := fun a j hj hh => y_none' m I h h2 hm hmp hmax O a j hj hh
  constructor
  · have e1 : Fintype.card (perpNodes M s mk) = Fintype.card {x // x ≠ i₁} := Fintype.card_congr (Equiv.subtypeEquivRight hK)
    rw [e1, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  · obtain ⟨c₀, hc₀⟩ : ∃ c₀, A.c = some c₀ := by
      have := hyn 0 0 (by omega) (Or.inr (by omega)); rw [A.y0] at this
      exact Option.ne_none_iff_exists'.mp this
    have hperp : ∀ a j, j < A.p a → (a ≠ 0 ∨ j + 2 < A.p 0) → ∀ k, A.y a j = some k → k ∈ perpNodes M s mk := by
      intro a j hj hh k hk
      rw [hK]
      intro hki
      rw [hki, ← hi₁] at hk
      by_cases h3 : 1 ≤ j
      · obtain ⟨h4, h5⟩ := A.inj a j 0 (A.p 0 - 2) h3 hj (by omega) (by omega) hk
        rcases hh with hh | hh
        · exact hh h4
        · omega
      · have : j = 0 := by omega
        rw [this, A.y0] at hk
        exact A.ne 0 (A.p 0 - 2) (by omega) (by omega) hk.symm
    have hcK : c₀ ∈ perpNodes M s mk := hperp 0 0 (by omega) (Or.inr (by omega)) c₀ (by rw [A.y0, hc₀])
    have hone : ∀ a j (hj : j < A.p a) (hh : a ≠ 0 ∨ j + 2 < A.p 0) (k : B) (hk : A.y a j = some k),
        (F16.coxeterGraph (F13.restrictMatrix M (perpNodes M s mk))).Reachable ⟨k, hperp a j hj hh k hk⟩ ⟨c₀, hcK⟩ := by
      intro a j
      induction j with
      | zero =>
        intro _ _ k hk
        rw [A.y0, hc₀, Option.some_inj] at hk; subst hk; exact SimpleGraph.Reachable.refl _
      | succ j ih =>
        intro h3 h4 k hk
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (hyn a j (by omega) (by omega))
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (by omega) (by omega) l hl)
        have h5 := A.adj a (j + 1) (by omega) h3
        rw [Nat.add_sub_cancel, hk, hl] at h5
        obtain ⟨h6, h7⟩ := adj_of m h0 h5
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => h6 (congrArg Subtype.val e), Or.inl h7⟩
    have hall : ∀ k : perpNodes M s mk, (F16.coxeterGraph (F13.restrictMatrix M (perpNodes M s mk))).Reachable k ⟨c₀, hcK⟩ := by
      rintro ⟨k, hk⟩
      by_cases h3 : some k = A.c
      · rw [hc₀, Option.some_inj] at h3; subst h3; exact SimpleGraph.Reachable.refl _
      · obtain ⟨a, j, h4, h5, h6⟩ := A.cover (some k) h3
        refine hone a j h5 ?_ k h6
        by_contra hc
        push Not at hc
        obtain ⟨rfl, h7⟩ := hc
        have h8 : j = A.p 0 - 2 ∨ j = A.p 0 - 1 := by omega
        rcases h8 with h8 | h8
        · rw [h8, hi₁, Option.some_inj] at h6; exact (hK k).mp hk h6.symm
        · rw [h8, ← ho] at h6; exact absurd h6 (by simp)
    have : Nonempty (perpNodes M s mk) := ⟨⟨c₀, hcK⟩⟩
    exact ⟨inferInstance, ⟨fun x y => (hall x).trans (hall y).symm⟩⟩

end perp

/-- From a root datum with one root length and a mark at least three: the extended diagram has three arms, in order. -/
theorem arms_of {s : B → ℝ} {Φ : Datum B} {mk : B → ℕ} (R : RootData cs s Φ mk) (I : Irr Φ) (h : SL M s Φ)
    (h3 : ∃ i, 3 ≤ mk i) : ∃ (h2 : 2 ≤ Fintype.card B) (A : Arms (ext R.model I h h2 R.mem R.one R.max)), Ord A := by
  have h2 : 2 ≤ Fintype.card B := by
    by_contra hc
    obtain ⟨i, hi⟩ := h3
    have hB : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h4 : ((mk i : ℤ)) • (Pi.single i 1 : B → ℤ) ∈ Φ.R := by
      have : ((mk i : ℤ)) • (Pi.single i 1 : B → ℤ) = fun i => (mk i : ℤ) := by
        funext j; rw [Subsingleton.elim j i]; simp
      rw [this]; exact R.mem
    rcases Φ.reduced i _ h4 with h5 | h5 <;> omega
  obtain ⟨i, hi⟩ := h3
  exact ⟨h2, exists_ord (E := ext R.model I h h2 R.mem R.one R.max) ⟨some i, by change (3 : ℤ) ≤ mk i; exact_mod_cast hi⟩⟩

/-- A mark at least three in rank at least five: every label is at most three. -/
theorem labels_three (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) (hn5 : 5 ≤ Fintype.card B)
    {s : B → ℝ} {Φ : Datum B} {mk : B → ℕ} (R : RootData cs s Φ mk) (h3 : ∃ i, 3 ≤ mk i) : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by
  obtain ⟨i₀, hi₀⟩ := h3
  have hle4 := P53D.labels_le_four cs hirr hn5
  have hpos := pos_label (cs := cs)
  intro i j
  have h5 : M i j ≠ 4 := fun h => by
    have := marks_le_two R.model (irr_of_model R.model hirr) hle4 hpos hn5 h R.mem R.one R.max i₀; omega
  have := hle4 i j; have := hpos i j; omega

end L103UNIFB

namespace L98PRJ
open F1 F16 L93Core L93Glue L93Arms
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

/-- **The setting exists**, for labels at most three and a mark at least three. -/
theorem exists_setting (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) (hlab : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3)
    {s : B → ℝ} {Φ : Datum B} {mk : B → ℕ} (R : RootData cs s Φ mk) (h3 : ∃ i, 3 ≤ mk i) :
    F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)) ∧ ∃ (Φ' : Datum (perpNodes M s mk)) (mk' : perpNodes M s mk → ℕ), Setting cs s Φ mk Φ' mk' := by
  have fin := finite_perp cs (perpNodes M s mk)
  have := Fintype.ofFinite (F13.restrictMatrix M (perpNodes M s mk)).Group
  have m := R.model
  have I := irr_of_model m hirr
  have h := sl_of_labels m hirr hlab
  obtain ⟨s0, hs0, h0⟩ := const_of_sl m h
  obtain ⟨h2, A, O⟩ := L103UNIFB.arms_of R I h h3
  obtain ⟨c1, c2⟩ := L103UNIFB.perp_nodes' m I h h2 R.mem R.one R.max O h0
  have hn := L103UNIFB.card_ge A
  rw [Fintype.card_option] at hn
  refine ⟨c2, ?_⟩
  obtain ⟨s', Φ', m'⟩ := exists_model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk))) (P53G.high_rank _ c2 (by omega))
  obtain ⟨s1, hs1, h1⟩ := const_of_sl m' (sl_of_labels m' c2 (fun i j => hlab i j))
  obtain ⟨mk', g1, g2, g3⟩ := highest (irr_of_model m' c2)
  have m2 := rescale m' (c := s0 / s1) (by positivity)
  have e : (fun i => s0 / s1 * s' i) = fun i : perpNodes M s mk => s i := by
    funext i; rw [h1, h0]; field_simp
  rw [e] at m2
  exact ⟨Φ', mk', R, ⟨s0, h0⟩, c1, m2, g1, g2, g3⟩

end L98PRJ

namespace L98PRJ
open F1 F16 L93Core L93Glue L93Arms
open Classical

open private HXP1K57BAux.exists_mobius from Library.Steps.P1k57

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} {mk : B → ℕ} {Φ' : Datum (perpNodes M s mk)} {mk' : perpNodes M s mk → ℕ}

theorem sl_of (m : Model cs s Φ) [Nonempty B] {s0 : ℝ} (h0 : ∀ i, s i = s0) : SL M s Φ :=
  ⟨s0 ^ 2 / 2, by have := pow_pos (L98P.s0_pos m h0) 2; linarith, fun β hβ => by
    unfold qf; rw [L98P.bf_self m h0 hβ]; ring⟩

/-- the product form of `θ^⊥` comes from the degrees of its invariants, and the last zero is `a + b`. -/
theorem flat_A2 (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') [Fintype (F13.restrictMatrix M (perpNodes M s mk)).Group]
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {μ' : Submodule ℝ (perpNodes M s mk →₀ ℝ) → Submodule ℝ (perpNodes M s mk →₀ ℝ) → ℤ}
    (hμ' : P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk))) μ')
    {b1 b2 : B → ℤ} (H : ChainA2 Φ b1 b2) :
    (good mk mk').card + 4 = Fintype.card B ∧ ∃ a b : ℕ,
      (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk))) μ' ⊤ t =
        (t - 1) * (t - a) * (t - b) * ∏ q ∈ good mk mk', (t - (q : ℤ))) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2) t = (t - 1) * (t - ((a : ℤ) + b)) * ∏ q ∈ good mk mk', (t - (q : ℤ)) := by
  obtain ⟨s0, h0⟩ := S.length
  obtain ⟨e, he⟩ := pf_top hμ'
  have hB : Nonempty B := hirr.1
  have hMx : ∀ i, mk i ≤ Finset.univ.sup mk := fun i => Finset.le_sup (Finset.mem_univ i)
  have hMx' : ∃ i, mk i = Finset.univ.sup mk := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty mk; exact ⟨i, hi.symm⟩
  have hcount := L98U.count_irr S.root.model h0 S.root.mem S.root.one S.root.max (perpNodes M s mk) rfl S.card S.perp.model S.perp.mem S.perp.one S.perp.max hirr H.1 H.2.1 H.2.2 hMx hMx'
  refine ⟨hcount, ?_⟩
  obtain ⟨a, b, h1, h2⟩ := L98J.last_zero_all S.root.model h0 S.root.mem S.root.one S.root.max (perpNodes M s mk) rfl S.card S.perp.model S.perp.mem S.perp.one S.perp.max hirr hμ hμ'
    hMx hcount e he H.1 H.2.1 H.2.2
  have nat : ∀ c : ℤ, (c = a ∨ c = b) → ∃ n : ℕ, c = n := by
    intro c hc
    have h3 := h1 c
    have h4 : (c - a) * (c - b) = 0 := by rcases hc with rfl | rfl <;> ring
    rw [h4, mul_zero, zero_mul, he, Finset.prod_eq_zero_iff] at h3
    obtain ⟨i, _, hi⟩ := h3
    exact ⟨e i, by linarith⟩
  obtain ⟨a', rfl⟩ := nat a (Or.inl rfl)
  obtain ⟨b', rfl⟩ := nat b (Or.inr rfl)
  refine ⟨a', b', fun t => ?_, h2⟩
  rw [h1, show L98H.TT (Finset.univ.sup mk) mk' = good mk mk' from rfl]; ring

theorem flat_A3 (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') [Fintype (F13.restrictMatrix M (perpNodes M s mk)).Group]
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) (hone : ∀ i, mk' i = 1) {b1 b2 b3 : B → ℤ} (H : ChainA3 Φ b1 b2 b3) :
    Fintype.card B = 6 ∧ ∀ t : ℤ, P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3) t =
      (t - 1) * ∏ q ∈ Finset.Icc 3 (Fintype.card B - 2), (t - ((q : ℕ) : ℤ)) := by
  obtain ⟨s0, h0⟩ := S.length
  have hB : Nonempty B := hirr.1
  obtain ⟨⟨m1, m2, m3⟩, p12, p23, p13⟩ := H
  have p21 : val (Φ.cor b2) b1 = -1 := by rw [← pr_symm S.root.model (sl_of S.root.model h0) m1 m2, p12]
  have h1 := (L98U.a3_all S.root.model h0 S.root.mem S.root.one S.root.max (perpNodes M s mk) rfl S.card S.perp.model S.perp.mem S.perp.one S.perp.max hirr hone hμ m1 m2 m3 p21 p23 p13)
  refine ⟨h1.1, fun t => ?_⟩
  rw [← h1.2 t, inf_comm (kerR M s b1)]; rfl

theorem flat_A4 (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') [Fintype (F13.restrictMatrix M (perpNodes M s mk)).Group]
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) (h3 : ∃ i, mk' i = 3) {b1 b2 b3 b4 : B → ℤ} (H : ChainA4 Φ b1 b2 b3 b4) :
    Fintype.card B = 8 ∧ ∀ t : ℤ, P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4) t =
      (t - 1) * (t - (Fintype.card B - 1)) * (t - Fintype.card B) * (t - (Fintype.card B + 1)) := by
  obtain ⟨s0, h0⟩ := S.length
  have hB : Nonempty B := hirr.1
  have h1 := (L98A4.a4_all S.root.model h0 S.root.mem S.root.one S.root.max (perpNodes M s mk) rfl S.card S.perp.model S.perp.mem S.perp.one S.perp.max hirr h3 hμ
    (L98DU.chain_of (L98K.sim S.root.model h0) H))
  refine ⟨h1.1, fun t => (h1.2 t).trans ?_⟩
  ring

/-! ### The split by the marks of `θ^⊥` -/

section marks
variable (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B)
  (A : Std (ext S.root.model I h h2 S.root.mem S.root.one S.root.max))

include A S in
/-- The number `q` of the marks is the greatest mark. -/
theorem sum_marks : (1 : ℤ) + ∑ i, (mk' i : ℤ) = 4 * (3 + 2 * A.s + A.b) - 6 ∧ (Fintype.card (perpNodes M s mk) : ℤ) = 5 + A.s + A.b := by
  have fin := finite_perp cs (perpNodes M s mk)
  have := Fintype.ofFinite (F13.restrictMatrix M (perpNodes M s mk)).Group
  obtain ⟨s0, h0⟩ := S.length
  obtain ⟨i₁, _, h1⟩ := one_node S.root.model I h h2 S.root.mem S.root.one S.root.max A
  obtain ⟨q, _, q2, q3, _⟩ := L98K.q_exists S.root.model h0 S.root.mem S.root.one S.root.max (perpNodes M s mk) rfl S.card (l := -Pi.single i₁ 1)
    (neg_mem Φ (Φ.simple_mem i₁)) (by rw [val_neg, h1, ite_eq_left rfl]) S.perp.model S.perp.mem S.perp.one S.perp.max
  have hn := A.card
  rw [Fintype.card_option] at hn
  have hc := S.card
  refine ⟨?_, by omega⟩
  have hn' : (Fintype.card B : ℤ) = 6 + A.s + A.b := by omega
  rw [hn'] at q3
  push_cast at q2
  rw [q2]
  rcases A.sb with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at q3 ⊢ <;> push_cast at q3 ⊢ <;> omega

include A S in
theorem marks_one (hs : A.s = 0) (hb : A.b = 0) : ∀ i, mk' i = 1 := by
  obtain ⟨h1, h3⟩ := sum_marks S I h h2 A
  rw [hs, hb] at h1 h3
  intro i
  have h4 := S.perp.one i
  by_contra hc
  have h5 : ∑ j : perpNodes M s mk, (1 : ℤ) < ∑ j, (mk' j : ℤ) :=
    Finset.sum_lt_sum (fun j _ => by exact_mod_cast S.perp.one j) ⟨i, Finset.mem_univ i, by exact_mod_cast (by omega : 1 < mk' i)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h3] at h5
  push_cast at h1 h5; omega

include A S in
/-- `θ^⊥` has itself a node with three arms, and the mark next to its greatest mark is three. -/
theorem mark_three (hirr' : F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk))) (hs : A.s = 1) : ∃ i, mk' i = 3 := by
  have fin := finite_perp cs (perpNodes M s mk)
  have := Fintype.ofFinite (F13.restrictMatrix M (perpNodes M s mk)).Group
  have hb : A.b = 1 := by have := A.hsb; have := A.hb; omega
  obtain ⟨h1, h3⟩ := sum_marks S I h h2 A
  rw [hs, hb] at h1 h3
  obtain ⟨s0, h0⟩ := S.length
  have hK : Nonempty (perpNodes M s mk) := hirr'.1
  have m' := S.perp.model
  have I' := irr_of_model m' hirr'
  have h' : SL _ _ Φ' := sl_of m' (fun i => h0 i)
  have h2' : 2 ≤ Fintype.card (perpNodes M s mk) := by omega
  have hbig : ∃ i, 3 ≤ mk' i := by
    by_contra! hc
    have h5 : ∑ j, (mk' j : ℤ) ≤ ∑ j : perpNodes M s mk, (2 : ℤ) := Finset.sum_le_sum fun j _ => by have := hc j; omega
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h3] at h5
    push_cast at h1 h5; omega
  obtain ⟨i, hi⟩ := hbig
  obtain ⟨A'⟩ := exists_std (E := ext m' I' h' h2' S.perp.mem S.perp.one S.perp.max) ⟨some i, by change (3 : ℤ) ≤ mk' i; exact_mod_cast hi⟩
  have hn := A'.card
  rw [Fintype.card_option] at hn
  have hs' := A'.hsb; have hb' := A'.hb; have hp := A'.p0
  have e1 : A'.s = 0 := by push_cast at h3; omega
  have e2 : A'.b = 1 := by push_cast at h3; omega
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (y_none m' I' h' h2' S.perp.mem S.perp.one S.perp.max A' 0 1 (by omega) (Or.inr (by omega)))
  have h6 := A'.mark 0 1 (by omega)
  rw [hj, A'.q0, A'.M, e1, e2] at h6
  change (mk' j : ℤ) = _ at h6
  exact ⟨j, by push_cast at h6; omega⟩
end marks

/-- The nodes of a chain are roots with the products of a chain. -/
theorem chain_val {N : Finset B} {r : ℕ} {v : Fin r → B} (c : Ch Φ r v N) (a b : Fin r) :
    val (Φ.cor (Pi.single (v a) 1)) (Pi.single (v b) 1) = U93Pat.C r a b := by rw [val_single, c.hC]

theorem places (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') (hirr' : F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)))
    (h3 : ∃ i, 3 ≤ mk i) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd3 : 3 ≤ Module.finrank ℝ X) (hdn : Module.finrank ℝ X + 2 ≤ Fintype.card B) :
    (∃ T : Finset ℕ, Module.finrank ℝ X ≤ T.card + 1 ∧ ∀ t ∈ T, (∀ i, Nat.Coprime t (mk i)) ∧ P2T1.chiX cs μ X t = 0) ∨
    (Module.finrank ℝ X + 2 = Fintype.card B ∧ ∃ b1 b2, ChainA2 Φ b1 b2 ∧ ∀ t : ℤ, P2T1.chiX cs μ X t = P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2) t) ∨
    (Module.finrank ℝ X + 3 = Fintype.card B ∧ (∀ i, mk' i = 1) ∧ ∃ b1 b2 b3, ChainA3 Φ b1 b2 b3 ∧
      ∀ t : ℤ, P2T1.chiX cs μ X t = P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3) t) ∨
    (Module.finrank ℝ X + 4 = Fintype.card B ∧ (∃ i, mk' i = 3) ∧ ∃ b1 b2 b3 b4, ChainA4 Φ b1 b2 b3 b4 ∧
      ∀ t : ℤ, P2T1.chiX cs μ X t = P2T1.chiX cs μ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4) t) := by
  obtain ⟨s0, h0⟩ := S.length
  have m := S.root.model
  have hB : Nonempty B := hirr.1
  have I := irr_of_model m hirr
  have h := sl_of m h0
  have h2 : 2 ≤ Fintype.card B := by omega
  obtain ⟨i, hi⟩ := h3
  obtain ⟨A⟩ := exists_std (E := ext m I h h2 S.root.mem S.root.one S.root.max) ⟨some i, by change (3 : ℤ) ≤ mk i; exact_mod_cast hi⟩
  have hn := A.card
  rw [Fintype.card_option] at hn
  have zero : ∀ t : ℕ, Std.Good (ext m I h h2 S.root.mem S.root.one S.root.max) (Module.finrank ℝ X) t → P2T1.chiX cs μ X t = 0 := fun t ht =>
    zero_of_excl m S.root.mem S.root.one S.root.max hμ hX (good_excl m I h h2 S.root.mem S.root.one S.root.max ht)
  have cop : ∀ t : ℕ, Std.Good (ext m I h h2 S.root.mem S.root.one S.root.max) (Module.finrank ℝ X) t → ∀ i, Nat.Coprime t (mk i) := fun t ht i =>
    (good_excl m I h h2 S.root.mem S.root.one S.root.max ht).2.1 i
  rcases A.enough_all hd3 (by omega) with ⟨T, h4, h5⟩ | ⟨hp, T, h4, h5, h6⟩
  · exact Or.inl ⟨T, h4, fun t ht => ⟨cop t (h5 t ht), zero t (h5 t ht)⟩⟩
  by_cases hz : P2T1.chiX cs μ X ((Std.uu (Module.finrank ℝ X - 2 + A.s) : ℕ) : ℤ) = 0
  · refine Or.inl ⟨insert (Std.uu (Module.finrank ℝ X - 2 + A.s)) T, ?_, fun t ht => ?_⟩
    · rw [Finset.card_insert_of_notMem (fun hc => lt_irrefl _ (h6 _ hc))]; omega
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · refine ⟨fun i => Nat.isCoprime_iff_coprime.mp (A.coprime ?_ ?_ ?_ (some i)), hz⟩
        all_goals (have := A.hsb; have := A.hb; unfold Std.uu; omega)
      · exact ⟨cop t (h5 t ht), zero t (h5 t ht)⟩
  have hR := fun j => Φ.simple_mem j
  have hk : ∀ (j : B) (x : B →₀ ℝ), x ∈ kerR M s (Pi.single j 1) ↔ Bf (sv s (Pi.single j 1)) x = 0 := fun _ _ => LinearMap.mem_ker
  right
  obtain ⟨N, h7, ⟨hs, hd, v, c⟩ | ⟨hs, hb, hd, v, c⟩ | ⟨hs, hd, v, c⟩⟩ := short_chain m I h h2 S.root.mem S.root.one S.root.max A hμ hX hp hz
  · refine Or.inl ⟨by omega, _, _, ⟨hR (v 0), hR (v 1), by rw [chain_val c]; rfl⟩, fun t => ?_⟩
    rw [← h7]; congr 1; ext x
    rw [mem_chain m c, Fin.forall_fin_two, Submodule.mem_inf, hk, hk]
  · refine Or.inr (Or.inl ⟨by omega, marks_one S I h h2 A hs hb, _, _, _, ⟨⟨hR (v 0), hR (v 1), hR (v 2)⟩, by rw [chain_val c]; rfl, by rw [chain_val c]; rfl,
      by rw [chain_val c]; rfl⟩, fun t => ?_⟩)
    rw [← h7]; congr 1; ext x
    rw [mem_chain m c, Fin.forall_fin_succ, Fin.forall_fin_two, Submodule.mem_inf, Submodule.mem_inf, hk, hk, hk, and_assoc]; rfl
  · refine Or.inr (Or.inr ⟨by omega, mark_three S I h h2 A hirr' hs, _, _, _, _, ⟨⟨hR (v 0), hR (v 1), hR (v 2), hR (v 3)⟩,
      ⟨by rw [chain_val c]; rfl, by rw [chain_val c]; rfl, by rw [chain_val c]; rfl⟩, by rw [chain_val c]; rfl, by rw [chain_val c]; rfl,
      by rw [chain_val c]; rfl⟩, fun t => ?_⟩)
    rw [← h7]; congr 1; ext x
    rw [mem_chain m c, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_inf, hk, hk, hk, hk,
      and_assoc, and_assoc]; rfl

/-- **The product form at a mark of three or more.** Each side of the split gives `dim - 1` different zeros. -/
theorem product_marks (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') (hirr' : F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)))
    (h3 : ∃ i, 3 ≤ mk i) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  have fin := finite_perp cs (perpNodes M s mk)
  have := Fintype.ofFinite (F13.restrictMatrix M (perpNodes M s mk)).Group
  by_cases hd3 : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd3
  by_cases hdn : Fintype.card B ≤ Module.finrank ℝ X + 1
  · have hle : Module.finrank ℝ X ≤ Fintype.card B := by
      rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le X
    exact pf_big hirr (by omega) hμ hX hdn
  rcases places hirr S hirr' h3 hμ hX (by omega) (by omega) with ⟨T, h4, h5⟩ | ⟨hd, b1, b2, H, he⟩ | ⟨hd, h1, b1, b2, b3, H, he⟩ | ⟨hd, h1, b1, b2, b3, b4, H, he⟩
  · exact factor_of_zeros hμ hX T h4 fun t ht => (h5 t ht).2
  · obtain ⟨μ', hμ'⟩ := HXP1K57BAux.exists_mobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M (perpNodes M s mk)))
    obtain ⟨hc, a, b, _, h6⟩ := flat_A2 hirr S hμ hμ' H
    have h1 : 1 ∉ good mk mk' := by
      intro hc
      have h7 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hc).1).1
      obtain ⟨i⟩ := hirr.1
      have := S.root.one i; have := Finset.le_sup (f := mk) (Finset.mem_univ i); omega
    refine factor_of_zeros hμ hX (insert 1 (good mk mk')) (by rw [Finset.card_insert_of_notMem h1]; omega) (fun t ht => ?_)
    rw [he, h6]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · norm_num
    · rw [Finset.prod_eq_zero ht (sub_self _), mul_zero]
  · have h1' : 1 ∉ Finset.Icc 3 (Fintype.card B - 2) := by simp
    refine factor_of_zeros hμ hX (insert 1 (Finset.Icc 3 (Fintype.card B - 2))) (by rw [Finset.card_insert_of_notMem h1', Nat.card_Icc]; omega) (fun t ht => ?_)
    rw [he, (flat_A3 hirr S hμ h1 H).2]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · norm_num
    · rw [Finset.prod_eq_zero ht (sub_self _), mul_zero]
  · have h8 := flat_A4 hirr S hμ h1 H
    have h9 := h8.1
    refine factor_of_zeros hμ hX (insert 1 (Finset.Icc (Fintype.card B - 1) (Fintype.card B + 1))) ?_ (fun t ht => ?_)
    · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]; omega
    rw [he, h8.2]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · norm_num
    · rw [Finset.mem_Icc] at ht
      have h10 : (t : ℤ) = Fintype.card B - 1 ∨ (t : ℤ) = Fintype.card B ∨ (t : ℤ) = Fintype.card B + 1 := by omega
      rcases h10 with e | e | e <;> rw [e] <;> ring

end

/-- **Root systems.** An irreducible system of rank at least five has an integral root system; its marks are at most two, or the setting exists. -/
theorem exists_root (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) (hn5 : 5 ≤ Fintype.card B) :
    ∃ (s : B → ℝ) (Φ : Datum B) (mk : B → ℕ), RootData cs s Φ mk ∧ ((∀ i, mk i ≤ 2) ∨ ((∃ i, 3 ≤ mk i) ∧
      F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)) ∧ ∃ Φ' mk', Setting cs s Φ mk Φ' mk')) := by
  obtain ⟨s, Φ, m⟩ := exists_model cs (P53G.high_rank cs hirr hn5)
  obtain ⟨mk, h1, h2, h3⟩ := highest (irr_of_model m hirr)
  have R : RootData cs s Φ mk := ⟨m, h1, h2, h3⟩
  refine ⟨s, Φ, mk, R, ?_⟩
  by_cases h4 : ∀ i, mk i ≤ 2
  · exact Or.inl h4
  push Not at h4
  obtain ⟨i₀, hi₀⟩ := h4
  have h5 : ∃ i, 3 ≤ mk i := ⟨i₀, by omega⟩
  exact Or.inr ⟨h5, exists_setting cs hirr (L103UNIFB.labels_three cs hirr hn5 R h5) R h5⟩

/-- **The product form for every irreducible system.** -/
theorem product_all (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    PF cs μ X := by
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le X
  by_cases hn : Fintype.card B ≤ 4
  · exact pf_big hirr (by omega) hμ hX (by omega)
  obtain ⟨s, Φ, mk, R, h4 | ⟨h3, hirr', Φ', mk', S⟩⟩ := exists_root cs hirr (by omega)
  · exact roots_of_le_two R.model (irr_of_model R.model hirr) R.mem R.one R.max h4 hμ hX
  · exact product_marks hirr S hirr' h3 hμ hX

end L98PRJ

namespace L98PRJ
open F1 F16 L93Core L93Glue L93Arms
open Classical

open private HXP1K57BAux.exists_mobius from Library.Steps.P1k57

theorem cut_dim {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (P : Submodule ℝ V) (f : V →ₗ[ℝ] ℝ) {x : V} (hx : x ∈ P)
    (h : f x ≠ 0) : Module.finrank ℝ (P ⊓ LinearMap.ker f : Submodule ℝ V) + 1 = Module.finrank ℝ P := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  have h2 : LinearMap.range (f.domRestrict P) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact LinearMap.surjective (fun h0 => h (by have := LinearMap.congr_fun h0 ⟨x, hx⟩; simpa using this))
  have h3 : (LinearMap.ker (f.domRestrict P)).map P.subtype = P ⊓ LinearMap.ker f := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.subtype_apply, Submodule.mem_inf]
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun ⟨h4, h5⟩ => ⟨⟨y, h4⟩, h5, rfl⟩⟩
  rw [h2, finrank_top, Module.finrank_self, ← Submodule.finrank_map_subtype_eq, h3] at h1
  omega

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0)

include m h0 in
theorem form_val [Nonempty B] {β γ : B → ℤ} (hβ : β ∈ Φ.R) (_hγ : γ ∈ Φ.R) :
    Bf (sv s β) (sv s γ) = val (Φ.cor β) γ * (s0 ^ 2 / 2) ∧ Bf (sv s γ) (sv s β) = val (Φ.cor β) γ * (s0 ^ 2 / 2) := by
  have h1 := L98P.pr_form m h0 hβ γ
  rw [F16.Glue.geometricForm_comm (sv s γ)]
  constructor <;> linarith

include m h0 in
theorem dim_A2 [Nonempty B] {b1 b2 : B → ℤ} (H : ChainA2 Φ b1 b2) :
    P2T1.IsFlat cs (kerR M s b1 ⊓ kerR M s b2) ∧ Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 : 𝒮) + 2 = Fintype.card B := by
  obtain ⟨m1, m2, p12⟩ := H
  have hs := pow_pos (L98P.s0_pos m h0) 2
  have e11 := form_val m h0 m1 m1; have e22 := form_val m h0 m2 m2; have e12 := form_val m h0 m1 m2
  rw [Φ.cor_self _ m1] at e11; rw [Φ.cor_self _ m2] at e22; rw [p12] at e12
  constructor
  · have h1 := L98T.a3_flat m m1 m2 m2
    rwa [inf_assoc, inf_idem] at h1
  · have h1 := cut_dim (⊤ : 𝒮) (Bf (sv s b1)) (x := sv s b1) trivial (by rw [e11.1]; push_cast; linarith)
    have h2 := cut_dim (kerR M s b1) (Bf (sv s b2)) (x := sv s b1 + (2 : ℝ) • sv s b2)
      (LinearMap.mem_ker.mpr (by simp only [map_add, map_smul, smul_eq_mul]; rw [e11.1, e12.1]; push_cast; ring))
      (by simp only [map_add, map_smul, smul_eq_mul]; rw [e12.2, e22.1]; push_cast; linarith)
    rw [top_inf_eq, finrank_top, Module.finrank_finsupp_self] at h1
    change Module.finrank ℝ (kerR M s b1) + 1 = _ at h1
    change Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 : 𝒮) + 1 = _ at h2
    omega

include m h0 in
theorem dim_A3 [Nonempty B] {b1 b2 b3 : B → ℤ} (H : ChainA3 Φ b1 b2 b3) :
    P2T1.IsFlat cs (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3) ∧
      Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 : 𝒮) + 3 = Fintype.card B := by
  obtain ⟨⟨m1, m2, m3⟩, p12, p23, p13⟩ := H
  have hs := pow_pos (L98P.s0_pos m h0) 2
  have e11 := form_val m h0 m1 m1; have e22 := form_val m h0 m2 m2; have e33 := form_val m h0 m3 m3
  have e12 := form_val m h0 m1 m2; have e13 := form_val m h0 m1 m3; have e23 := form_val m h0 m2 m3
  rw [Φ.cor_self _ m1] at e11; rw [Φ.cor_self _ m2] at e22; rw [Φ.cor_self _ m3] at e33; rw [p12] at e12; rw [p13] at e13; rw [p23] at e23
  refine ⟨L98T.a3_flat m m1 m2 m3, ?_⟩
  have h1 := (dim_A2 m h0 ⟨m1, m2, p12⟩).2
  have h2 := cut_dim (kerR M s b1 ⊓ kerR M s b2) (Bf (sv s b3)) (x := sv s b1 + (2 : ℝ) • sv s b2 + (3 : ℝ) • sv s b3)
    ⟨LinearMap.mem_ker.mpr (by simp only [map_add, map_smul, smul_eq_mul]; rw [e11.1, e12.1, e13.1]; push_cast; ring),
      LinearMap.mem_ker.mpr (by simp only [map_add, map_smul, smul_eq_mul]; rw [e12.2, e22.1, e23.1]; push_cast; ring)⟩
    (by simp only [map_add, map_smul, smul_eq_mul]; rw [e13.2, e23.2, e33.1]; push_cast; linarith)
  change Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 : 𝒮) + 1 = _ at h2
  omega

include m h0 in
theorem dim_A4 [Nonempty B] {b1 b2 b3 b4 : B → ℤ} (H : ChainA4 Φ b1 b2 b3 b4) :
    P2T1.IsFlat cs (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4) ∧
      Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4 : 𝒮) + 4 = Fintype.card B := by
  obtain ⟨⟨m1, m2, m3, m4⟩, ⟨p12, p23, p34⟩, p13, p14, p24⟩ := H
  have hs := pow_pos (L98P.s0_pos m h0) 2
  have e11 := form_val m h0 m1 m1; have e22 := form_val m h0 m2 m2; have e33 := form_val m h0 m3 m3; have e44 := form_val m h0 m4 m4
  have e12 := form_val m h0 m1 m2; have e13 := form_val m h0 m1 m3; have e23 := form_val m h0 m2 m3
  have e14 := form_val m h0 m1 m4; have e24 := form_val m h0 m2 m4; have e34 := form_val m h0 m3 m4
  rw [Φ.cor_self _ m1] at e11; rw [Φ.cor_self _ m2] at e22; rw [Φ.cor_self _ m3] at e33; rw [Φ.cor_self _ m4] at e44
  rw [p12] at e12; rw [p13] at e13; rw [p23] at e23; rw [p14] at e14; rw [p24] at e24; rw [p34] at e34
  refine ⟨L98Pt.X4_flat m m1 m2 m3 m4, ?_⟩
  have h1 := (dim_A3 m h0 ⟨⟨m1, m2, m3⟩, p12, p23, p13⟩).2
  have h2 := cut_dim (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3) (Bf (sv s b4))
    (x := sv s b1 + (2 : ℝ) • sv s b2 + (3 : ℝ) • sv s b3 + (4 : ℝ) • sv s b4)
    ⟨⟨LinearMap.mem_ker.mpr (by simp only [map_add, map_smul, smul_eq_mul]; rw [e11.1, e12.1, e13.1, e14.1]; push_cast; ring),
      LinearMap.mem_ker.mpr (by simp only [map_add, map_smul, smul_eq_mul]; rw [e12.2, e22.1, e23.1, e24.1]; push_cast; ring)⟩,
      LinearMap.mem_ker.mpr (by simp only [map_add, map_smul, smul_eq_mul]; rw [e13.2, e23.2, e33.1, e34.1]; push_cast; ring)⟩
    (by simp only [map_add, map_smul, smul_eq_mul]; rw [e14.2, e24.2, e34.2, e44.1]; push_cast; linarith)
  change Module.finrank ℝ (kerR M s b1 ⊓ kerR M s b2 ⊓ kerR M s b3 ⊓ kerR M s b4 : 𝒮) + 1 = _ at h2
  omega
end

section
variable {s : B → ℝ} {Φ : Datum B} {mk : B → ℕ} {Φ' : Datum (perpNodes M s mk)} {mk' : perpNodes M s mk → ℕ}

/-- The parabolic system on the nodes orthogonal to the highest root is irreducible, at a mark of three or more. -/
theorem perp_irr (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') (h3 : ∃ i, 3 ≤ mk i) :
    F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)) := by
  obtain ⟨s0, h0⟩ := S.length
  have hB : Nonempty B := hirr.1
  have I := irr_of_model S.root.model hirr
  have h := sl_of S.root.model h0
  obtain ⟨h2, A, O⟩ := L103UNIFB.arms_of S.root I h h3
  exact (L103UNIFB.perp_nodes' S.root.model I h h2 S.root.mem S.root.one S.root.max O h0).2

/-- **The other side of the splits.** If no place of the list applies, there are `dim - 1` different zeros prime to the marks of `θ`. -/
theorem enough_zeros (hirr : F16.IsIrreducible M) (S : Setting cs s Φ mk Φ' mk') (hirr' : F16.IsIrreducible (F13.restrictMatrix M (perpNodes M s mk)))
    (h3 : ∃ i, 3 ≤ mk i) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (hdn : Module.finrank ℝ X + 3 ≤ Fintype.card B)
    (hA3 : Module.finrank ℝ X + 3 = Fintype.card B → ¬ ∀ i, mk' i = 1) (hA4 : Module.finrank ℝ X + 4 = Fintype.card B → ¬ ∃ i, mk' i = 3) :
    ∃ T : Finset ℕ, Module.finrank ℝ X ≤ T.card + 1 ∧ ∀ t ∈ T, (∀ i, Nat.Coprime t (mk i)) ∧ P2T1.chiX cs μ X t = 0 := by
  by_cases hd3 : 3 ≤ Module.finrank ℝ X
  · rcases places hirr S hirr' h3 hμ hX hd3 (by omega) with h | ⟨hd, _⟩ | ⟨hd, h1, _⟩ | ⟨hd, h1, _⟩
    · exact h
    · omega
    · exact absurd h1 (hA3 hd)
    · exact absurd h1 (hA4 hd)
  · by_cases hd0 : X = ⊥
    · exact ⟨∅, by rw [hd0]; simp, fun t ht => absurd ht (by simp)⟩
    · obtain ⟨q, _, _, hq⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hd0
      refine ⟨{1}, by rw [Finset.card_singleton]; omega, fun t ht => ?_⟩
      rw [Finset.mem_singleton.mp ht]
      exact ⟨fun i => Nat.coprime_one_left _, by rw [hq]; simp⟩
end

/-- The exponents of all flats at the same time. -/
theorem exists_exp (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) :
    ∃ b : (X : 𝒮) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b := by
  have h (X : 𝒮) : ∃ e : Fin (Module.finrank ℝ X) → ℕ, P2T1.IsFlat cs X → ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (e i : ℤ)) := by
    by_cases hX : P2T1.IsFlat cs X
    · obtain ⟨e, he⟩ := product_all cs hirr hμ hX
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hX h).elim⟩
  choose b hb using h
  exact ⟨b, fun X hX t => hb X hX t⟩

theorem exists_mob (cs : CoxeterSystem M W) : ∃ μ : 𝒮 → 𝒮 → ℤ, P2T1.IsMobius cs μ := HXP1K57BAux.exists_mobius cs

theorem fact53 : P1T53R.FACT53 := fun _ _ _ _ _ _ _ _ cs hirr _ hμ _ hX => product_all cs hirr hμ hX

end L98PRJ

namespace L98PRJ
open F1 F16 FUSS P1OF L93Core L93Glue L93Arms
open Classical

theorem expo : L93PROD.EXPO := fun _ _ _ _ _ _ _ _ cs hirr => ⟨exists_mob cs, fun _ hμ => exists_exp cs hirr hμ⟩

theorem cl_block : CL_BLOCK := by
  intro B W _ _ M _ _ _ cs hirr χ m hm μ hμ b hb
  obtain ⟨hB, hH, _⟩ := P1T53R.unitProof_P1T53R fact53
  obtain ⟨ρ₀, hρ₀⟩ := HXP1H12CAux.label_order_exists cs χ m
  obtain ⟨ρ₁, hρ₁⟩ := HXP1H12CAux.label_order_exists cs (P1T51B.swapC χ) m
  obtain ⟨h1, h2⟩ := hH B W M cs hirr χ m hm μ hμ
  refine ⟨fun ρ hρ X hX => ?_, fun ρ' hρ' X hX => ?_, h1.trans ?_, h2.trans ?_⟩
  · rw [(hB B W M cs hirr χ m hm ρ hρ ρ₁ hρ₁ μ hμ X hX).1, hb X hX]
  · rw [(hB B W M cs hirr χ m hm ρ₀ hρ₀ ρ' hρ' μ hμ X hX).2, hb X hX]
  · exact finsum_congr fun X => finsum_congr fun hX => by rw [hb X hX]
  · exact finsum_congr fun X => finsum_congr fun hX => by rw [hb X hX]

theorem unitProof_L98PRJ : UNIT_L98PRJ := by
  refine ⟨⟨fact53, P1T53R.unitProof_P1T53R fact53, expo, P1T63.unitProof_P1T63⟩, cl_block, fun B W _ _ M _ _ _ cs hirr hn => exists_root cs hirr hn, ?_, ?_, ?_, ?_⟩
  · intro B W _ _ M _ _ _ cs hirr s Φ mk Φ' mk' S μ hμ _ μ' hμ' b1 b2 H
    obtain ⟨s0, h0⟩ := S.length
    have hB : Nonempty B := hirr.1
    exact ⟨dim_A2 S.root.model h0 H, flat_A2 hirr S hμ hμ' H⟩
  · intro B W _ _ M _ _ _ cs hirr s Φ mk Φ' mk' S μ hμ b1 b2 b3 H X hX
    obtain ⟨s0, h0⟩ := S.length
    have hB : Nonempty B := hirr.1
    have fin := finite_perp cs (perpNodes M s mk)
    have := Fintype.ofFinite (F13.restrictMatrix M (perpNodes M s mk)).Group
    obtain ⟨h1, h2⟩ := dim_A3 S.root.model h0 H
    rw [← hX] at h1 h2
    refine ⟨⟨h1, h2⟩, fun hone => by rw [hX]; exact flat_A3 hirr S hμ hone H, fun ⟨i, hi⟩ => ⟨product_all cs hirr hμ h1, fun h3 => ?_⟩⟩
    refine enough_zeros hirr S (perp_irr hirr S h3) h3 hμ h1 (by omega) (fun _ hc => by have := hc i; omega) (fun h4 => by omega)
  · intro B W _ _ M _ _ _ cs hirr s Φ mk Φ' mk' S μ hμ b1 b2 b3 b4 H X hX
    obtain ⟨s0, h0⟩ := S.length
    have hB : Nonempty B := hirr.1
    have fin := finite_perp cs (perpNodes M s mk)
    have := Fintype.ofFinite (F13.restrictMatrix M (perpNodes M s mk)).Group
    obtain ⟨h1, h2⟩ := dim_A4 S.root.model h0 H
    rw [← hX] at h1 h2
    refine ⟨⟨h1, h2⟩, fun h3 => by rw [hX]; exact flat_A4 hirr S hμ h3 H, fun hno => ⟨product_all cs hirr hμ h1, fun h3 => ?_⟩⟩
    exact enough_zeros hirr S (perp_irr hirr S h3) h3 hμ h1 (by omega) (fun h4 => by omega) (fun _ ⟨i, hi⟩ => hno i hi)
  · intro B W _ _ M _ _ _ cs hirr s Φ mk Φ' mk' S h3 μ hμ X hX hd3 hdn
    exact places hirr S (perp_irr hirr S h3) h3 hμ hX hd3 hdn

end L98PRJ
