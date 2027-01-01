/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LS44

/-- The plane bracket `[x, y] = x₁ y₂ - x₂ y₁`. -/
def br (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- `S h t = sin (π t / h)`. -/
noncomputable def S (h : ℕ) (t : ℤ) : ℝ := Real.sin (Real.pi * (t : ℝ) / (h : ℝ))

/-- A record: Coxeter number, size, matrix, row times, column times. -/
structure Block where
  h : ℕ
  n : ℕ
  G : Matrix (Fin n) (Fin n) ℝ
  rt : Fin n → ℤ
  ct : Fin n → ℤ

/-- `w i j = [u i, v j]`. -/
def w (u v : ℤ → ℝ × ℝ) (i j : ℤ) : ℝ := br (u i) (v j)

/-- `Δ_{ik;jl} = [u i, u k] [v j, v l]`. -/
def Δ (u v : ℤ → ℝ × ℝ) (i k j l : ℤ) : ℝ := br (u i) (u k) * br (v j) (v l)

/-- `κ = S(j-i-1) S(l-k-1) / (S(k-i) S(l-j))`. -/
noncomputable def κ (h : ℕ) (i k j l : ℤ) : ℝ :=
  S h (j - i - 1) * S h (l - k - 1) / (S h (k - i) * S h (l - j))

/-- `Q_{ik;jl} = w i j * w k l - κ Δ_{ik;jl}`. -/
noncomputable def Q (h : ℕ) (u v : ℤ → ℝ × ℝ) (i k j l : ℤ) : ℝ :=
  w u v i j * w u v k l - κ h i k j l * Δ u v i k j l

/-- `i` is a row time of the library. -/
def IsRow (B : Block) (i : ℤ) : Prop := ∃ a, B.rt a = i
/-- `j` is a column time of the library. -/
def IsCol (B : Block) (j : ℤ) : Prop := ∃ b, B.ct b = j

def Admissible (B : Block) (u v : ℤ → ℝ × ℝ) : Prop :=
  (∀ i j : ℤ, IsRow B i → IsCol B j → 1 ≤ j - i → j - i ≤ (B.h : ℤ) + 1 → 0 < w u v i j) ∧
  (∀ i k j l : ℤ, IsRow B i → IsRow B k → IsCol B j → IsCol B l →
      i < k → k < j → j < l → l ≤ i + (B.h : ℤ) + 1 → 0 < Q B.h u v i k j l)

/-- `F_G = sign (det G) * det (G_ab * w (rt a) (ct b))`. -/
noncomputable def F (B : Block) (u v : ℤ → ℝ × ℝ) : ℝ :=
  Real.sign B.G.det * (Matrix.of fun a b => B.G a b * w u v (B.rt a) (B.ct b)).det

/-- The golden ratio `f = (1 + √5)/2` of the `H₄` rows. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def blk1 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -1, -1, 0; 1, 0, 1, 1, 0; 1, 1, 0, 0, 0; 0, 0, -2, -1, -2; 0, 0, 2, 1, 1]
  rt := ![0, 1, 1, 2, 3]
  ct := ![3, 4, 6, 7, 9]

noncomputable def blk2 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -1, -1, 0; 1, 0, 1, 1, 0; 1, 1, 0, 0, 0; 0, 0, -2, -1, -2; 0, 0, 2, 1, 1]
  rt := ![0, 1, 1, 2, 3]
  ct := ![4, 5, 6, 7, 10]

noncomputable def blk3 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -1, -1, 0; 1, 0, 1, 1, 0; 1, 1, 0, 0, 0; 0, 0, -2, -1, -2; 0, 0, 2, 1, 1]
  rt := ![0, 1, 1, 2, 3]
  ct := ![3, 4, 6, 7, 10]

noncomputable def blk4 : Block where
  h := 12
  n := 5
  G := !![-1, -1, 0, 0, 0; -2, -1, -2, 0, -2; 2, 1, 1, 0, 1; 0, 0, 0, -1, -1; 0, 0, 1, 1, 1]
  rt := ![0, 2, 3, 5, 6]
  ct := ![6, 7, 8, 8, 9]

noncomputable def blk5 : Block where
  h := 12
  n := 5
  G := !![-1, -1, 0, 0, 0; -2, -1, -2, 0, -2; 2, 1, 1, 0, 1; 0, 0, 0, -1, -1; 0, 0, 1, 1, 1]
  rt := ![0, 3, 4, 5, 6]
  ct := ![7, 8, 9, 9, 10]

noncomputable def blk6 : Block where
  h := 12
  n := 5
  G := !![-1, -1, 0, 0, 0; -2, -1, -2, 0, -2; 2, 1, 1, 0, 1; 0, 0, 0, -1, -1; 0, 0, 1, 1, 1]
  rt := ![0, 3, 4, 6, 7]
  ct := ![7, 8, 9, 9, 10]

noncomputable def blk7 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -1, 0, 0; 1, 0, 1, 0, 0; -1, -1, 0, -1, -2; 2, 2, 0, 1, 2; 0, 0, 0, 1, 1]
  rt := ![0, 1, 2, 3, 6]
  ct := ![10, 11, 11, 12, 13]

noncomputable def blk8 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -1, 0, 0; 1, 0, 1, 0, 0; -1, -1, 0, -1, -2; 2, 2, 0, 1, 2; 0, 0, 0, 1, 1]
  rt := ![0, 1, 3, 4, 7]
  ct := ![11, 12, 12, 13, 14]

noncomputable def blk9 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -1, 0, 0; 1, 0, 1, 0, 0; -1, -1, 0, -1, -2; 2, 2, 0, 1, 2; 0, 0, 0, 1, 1]
  rt := ![0, 1, 3, 4, 6]
  ct := ![11, 12, 12, 13, 14]

noncomputable def blk10 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -2, 0, 0; 2, 1, 2, 0, 0; 0, -1, -1, 0, -1; 0, 0, 0, -1, -1; 0, 1, 1, 1, 1]
  rt := ![0, 1, 2, 2, 3]
  ct := ![7, 10, 11, 12, 13]

noncomputable def blk11 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -2, 0, 0; 2, 1, 2, 0, 0; 0, -1, -1, 0, -1; 0, 0, 0, -1, -1; 0, 1, 1, 1, 1]
  rt := ![0, 1, 2, 2, 3]
  ct := ![8, 10, 11, 13, 14]

noncomputable def blk12 : Block where
  h := 12
  n := 5
  G := !![-1, -1, -2, 0, 0; 2, 1, 2, 0, 0; 0, -1, -1, 0, -1; 0, 0, 0, -1, -1; 0, 1, 1, 1, 1]
  rt := ![0, 1, 2, 2, 3]
  ct := ![7, 10, 11, 13, 14]

noncomputable def blk13 : Block where
  h := 12
  n := 6
  G := !![-1, -1, -1, 0, 0, 0; 1, 0, 1, 0, 0, 0; -2, -2, -1, -2, 0, -2; 2, 2, 1, 1, 0, 1; 0, 0, 0, 0, -1, -1; 0, 0, 0, 1, 1, 1]
  rt := ![0, 1, 2, 3, 5, 6]
  ct := ![6, 7, 7, 8, 8, 9]

noncomputable def blk14 : Block where
  h := 12
  n := 6
  G := !![-1, -1, -1, -1, 0, 0; 1, 0, 1, 1, 0, 0; 1, 1, 0, 0, 0, 0; 0, 0, -2, -1, 0, -2; 0, 0, 0, 0, -1, -1; 0, 0, 2, 1, 1, 2]
  rt := ![0, 1, 1, 2, 2, 3]
  ct := ![3, 4, 6, 7, 8, 9]

noncomputable def blk15 : Block where
  h := 12
  n := 6
  G := !![-1, -1, -2, 0, 0, 0; 2, 1, 2, 0, 0, 0; 0, -1, -1, 0, -1, 0; 0, 0, 0, -1, -1, -1; 0, 1, 1, 1, 1, 1; 0, 0, 0, 1, 1, 0]
  rt := ![0, 1, 2, 2, 3, 10]
  ct := ![7, 10, 11, 12, 13, 13]

noncomputable def blk16 : Block where
  h := 12
  n := 6
  G := !![-1, 0, -1, 0, 0, 0; 0, -1, -1, -1, 0, 0; 1, 1, 1, 1, 0, 0; 0, -1, -1, 0, -1, -2; 0, 2, 2, 0, 1, 2; 0, 0, 0, 0, 1, 1]
  rt := ![0, 0, 1, 2, 3, 6]
  ct := ![3, 10, 11, 11, 12, 13]

noncomputable def blk17 : Block where
  h := 12
  n := 6
  G := !![-2, -1, -1, -2, 0, 0; 1, 1, 0, 0, 0, 0; 2, 0, 1, 2, 0, 0; 0, 0, -1, -1, 0, -1; 0, 0, 0, 0, -1, -1; 0, 0, 1, 1, 1, 1]
  rt := ![0, 1, 1, 2, 2, 3]
  ct := ![8, 9, 10, 11, 13, 14]

noncomputable def blk18 : Block where
  h := 12
  n := 6
  G := !![-1, -1, -1, 0, 0, 0; 1, 0, 1, 0, 0, 0; -1, -1, 0, -2, -1, -2; 2, 2, 0, 2, 1, 2; 0, 0, 0, 0, -1, -1; 0, 0, 0, 1, 1, 1]
  rt := ![0, 1, 3, 4, 5, 6]
  ct := ![11, 12, 12, 13, 13, 14]

noncomputable def blk19 : Block where
  h := 12
  n := 6
  G := !![-1, 0, -1, 0, 0, 0; -1, -1, -1, -1, -1, 0; 1, 0, 0, 1, 1, 0; 1, 1, 1, 0, 0, 0; 0, 0, 0, -2, -1, -2; 0, 0, 0, 2, 1, 1]
  rt := ![0, 7, 8, 8, 9, 10]
  ct := ![11, 11, 12, 13, 14, 17]

noncomputable def blk20 : Block where
  h := 12
  n := 6
  G := !![-1, -1, 0, 0, 0, 0; -2, -1, -2, 0, -2, 0; 2, 1, 1, 0, 1, 0; 0, 0, -1, -1, -1, -1; 0, 0, 1, 0, 0, 1; 0, 0, 1, 1, 1, 0]
  rt := ![0, 3, 4, 5, 6, 6]
  ct := ![7, 8, 9, 9, 10, 17]

noncomputable def blk21 : Block where
  h := 12
  n := 6
  G := !![-1, 0, -1, 0, 0, 0; 0, 0, 0, -1, -1, 0; 0, -1, -1, 0, 0, -1; 1, 1, 1, 1, 1, 1; 0, 1, 1, 0, 0, 0; 0, 0, 0, 1, 0, 1]
  rt := ![0, 3, 5, 6, 7, 10]
  ct := ![10, 11, 12, 12, 13, 14]

noncomputable def blk22 : Block where
  h := 18
  n := 6
  G := !![-1, 0, -1, 0, 0, 0; 0, 0, 0, -1, -1, 0; 0, -1, -1, 0, 0, -1; 1, 1, 1, 1, 1, 1; 0, 1, 1, 0, 0, 0; 0, 0, 0, 1, 0, 1]
  rt := ![0, 3, 6, 7, 10, 16]
  ct := ![16, 16, 18, 18, 19, 20]

noncomputable def blk23 : Block where
  h := 12
  n := 6
  G := !![0, -1, -1, -1, 0, 0; -1, -1, -1, -1, -1, 0; 0, 0, -1, 0, -1, -1; 1, 1, 1, 1, 0, 0; 0, 1, 1, 0, 1, 1; 0, 0, 1, 0, 1, 0]
  rt := ![0, 1, 2, 2, 3, 4]
  ct := ![4, 7, 9, 10, 11, 14]

noncomputable def blk24 : Block where
  h := 18
  n := 6
  G := !![0, -1, -1, -1, 0, 0; -1, -1, -1, -1, -1, 0; 0, 0, -1, 0, -1, -1; 1, 1, 1, 1, 0, 0; 0, 1, 1, 0, 1, 1; 0, 0, 1, 0, 1, 0]
  rt := ![0, 1, 2, 2, 3, 4]
  ct := ![4, 10, 14, 15, 17, 20]

noncomputable def blk25 : Block where
  h := 12
  n := 6
  G := !![0, -1, 0, -1, 0, 0; -1, -1, 0, -1, -1, 0; 0, 0, -1, -1, -1, -1; 1, 1, 0, 1, 0, 0; 0, 1, 1, 1, 1, 1; 0, 0, 1, 1, 1, 0]
  rt := ![0, 1, 2, 2, 3, 4]
  ct := ![4, 7, 8, 9, 11, 14]

noncomputable def blk26 : Block where
  h := 18
  n := 6
  G := !![0, -1, 0, -1, 0, 0; -1, -1, 0, -1, -1, 0; 0, 0, -1, -1, -1, -1; 1, 1, 0, 1, 0, 0; 0, 1, 1, 1, 1, 1; 0, 0, 1, 1, 1, 0]
  rt := ![0, 1, 2, 2, 3, 4]
  ct := ![4, 7, 9, 10, 14, 20]

noncomputable def blk27 : Block where
  h := 12
  n := 6
  G := !![-1, 0, -1, 0, 0, 0; 0, 0, 0, -1, -1, 0; -1, -1, -1, -1, -1, -1; 1, 0, 0, 1, 1, 0; 0, 1, 1, 0, 0, 0; 0, 0, 0, 1, 0, 1]
  rt := ![0, 3, 4, 5, 7, 10]
  ct := ![10, 11, 12, 12, 13, 14]

noncomputable def blk28 : Block where
  h := 18
  n := 6
  G := !![0, -1, 0, -1, 0, 0; -1, -1, 0, -1, -1, 0; 1, 1, 0, 1, 0, 0; 0, 0, -1, -1, -1, -1; 0, 1, 1, 1, 1, 1; 0, 0, 1, 1, 1, 0]
  rt := ![0, 1, 2, 3, 4, 7]
  ct := ![4, 10, 13, 14, 17, 20]

noncomputable def blk29 : Block where
  h := 18
  n := 6
  G := !![0, -1, 0, -1, 0, 0; -1, -1, 0, -1, -1, 0; 0, 0, -1, -1, -1, -1; 1, 1, 0, 1, 0, 0; 0, 0, 1, 1, 1, 0; 0, 1, 1, 1, 1, 1]
  rt := ![0, 1, 2, 2, 4, 4]
  ct := ![4, 10, 13, 14, 17, 20]

noncomputable def blk30 : Block where
  h := 18
  n := 6
  G := !![0, -1, -1, -1, 0, 0; -1, -1, -1, -1, -1, 0; 0, 0, -1, 0, -1, -1; 0, 1, 1, 0, 1, 1; 1, 1, 1, 1, 0, 0; 0, 0, 1, 0, 1, 0]
  rt := ![0, 2, 2, 3, 3, 7]
  ct := ![5, 13, 15, 16, 17, 20]

noncomputable def blk31 : Block where
  h := 18
  n := 6
  G := !![0, -1, -1, -1, 0, 0; -1, -1, -1, -1, -1, 0; 0, 0, -1, 0, -1, -1; 0, 1, 1, 0, 1, 1; 1, 1, 1, 1, 0, 0; 0, 0, 1, 0, 1, 0]
  rt := ![0, 4, 4, 5, 5, 7]
  ct := ![7, 10, 12, 13, 17, 22]

noncomputable def blk32 : Block where
  h := 18
  n := 6
  G := !![0, -1, -1, -1, 0, 0; -1, -1, -1, -1, -1, 0; 0, 0, -1, 0, -1, -1; 0, 1, 1, 0, 1, 1; 1, 1, 1, 1, 0, 0; 0, 0, 1, 0, 1, 0]
  rt := ![0, 4, 4, 5, 5, 7]
  ct := ![7, 10, 12, 13, 14, 22]

noncomputable def blk33 : Block where
  h := 18
  n := 6
  G := !![-1, -1, -1, -1, -1, 0; 0, -1, -1, -1, 0, 0; 1, 1, 1, 1, 0, 0; 0, 0, -1, 0, -1, -1; 0, 1, 1, 0, 1, 1; 0, 0, 1, 0, 1, 0]
  rt := ![0, 1, 4, 5, 6, 8]
  ct := ![8, 11, 13, 14, 15, 23]

noncomputable def blk34 : Block where
  h := 18
  n := 6
  G := !![-1, 0, -1, 0, 0, 0; 0, 0, 0, -1, 0, -1; -1, -1, -1, -1, -1, -1; 1, 0, 0, 1, 0, 1; 0, 1, 1, 0, 0, 0; 0, 0, 0, 1, 1, 0]
  rt := ![0, 8, 9, 10, 12, 15]
  ct := ![15, 17, 18, 19, 22, 23]

noncomputable def blk35 : Block where
  h := 30
  n := 4
  G := !![-φ, -(1 + φ), -(1 + 2 * φ), -(1 + 2 * φ); φ, φ, (1 + φ), (1 + φ); 0, φ, φ, φ; 0, 0, φ, 1]
  rt := ![0, 1, 2, 3]
  ct := ![6, 7, 8, 9]

noncomputable def blk36 : Block where
  h := 30
  n := 4
  G := !![-φ, -φ, -(1 + φ), -1; -1, -(2 + φ), -(1 + 2 * φ), -φ; φ, (1 + 2 * φ), (2 + 2 * φ), φ; 1, (1 + φ), (1 + φ), φ]
  rt := ![0, 2, 3, 4]
  ct := ![15, 16, 18, 21]

noncomputable def blk37 : Block where
  h := 30
  n := 4
  G := !![-φ, -(1 + φ), -(1 + φ), -1; -φ, -(2 + 2 * φ), -(1 + 2 * φ), -φ; φ, (1 + 2 * φ), (2 + φ), 1; 1, (1 + φ), φ, φ]
  rt := ![0, 1, 2, 4]
  ct := ![15, 18, 20, 21]

noncomputable def blk38 : Block where
  h := 30
  n := 4
  G := !![0, -(1 + φ), -(1 + φ), -1; -φ, -φ, -(1 + φ), -1; φ, (1 + φ), (2 * φ), φ; 1, φ, (1 + φ), 0]
  rt := ![0, 3, 5, 6]
  ct := ![17, 18, 19, 21]

noncomputable def blk39 : Block where
  h := 30
  n := 4
  G := !![0, -(1 + φ), -φ, -1; -φ, -(1 + φ), -(1 + φ), -1; φ, (2 * φ), (1 + φ), φ; 1, (1 + φ), (1 + φ), 0]
  rt := ![0, 3, 5, 6]
  ct := ![17, 19, 20, 21]

noncomputable def blk40 : Block where
  h := 30
  n := 4
  G := !![-φ, -φ, -(1 + φ), -1; -φ, -(1 + 2 * φ), -(2 + 2 * φ), -φ; φ, (2 * φ), (1 + 2 * φ), 1; 1, (1 + φ), (1 + φ), φ]
  rt := ![0, 1, 2, 4]
  ct := ![15, 16, 18, 21]

noncomputable def blk41 : Block where
  h := 30
  n := 4
  G := !![0, -(1 + φ), -φ, -1; -φ, -(2 * φ), -(1 + φ), -φ; 1, (1 + φ), φ, φ; 1, (1 + φ), (1 + φ), 0]
  rt := ![0, 1, 3, 6]
  ct := ![17, 19, 20, 21]

noncomputable def blk42 : Block where
  h := 30
  n := 4
  G := !![-φ, -(1 + φ), -(1 + φ), -1; -1, -(1 + 2 * φ), -(2 * φ), -φ; φ, (2 + 2 * φ), (1 + 2 * φ), φ; 1, (1 + φ), φ, φ]
  rt := ![0, 2, 3, 4]
  ct := ![15, 18, 20, 21]

noncomputable def blk43 : Block where
  h := 30
  n := 4
  G := !![0, -(1 + φ), -(1 + φ), -1; -φ, -(1 + φ), -(2 * φ), -φ; 1, (1 + φ), (1 + φ), φ; 1, φ, (1 + φ), 0]
  rt := ![0, 1, 3, 6]
  ct := ![17, 18, 19, 21]

noncomputable def blk44 : Block where
  h := 30
  n := 4
  G := !![-1, -φ, 0, 0; -φ, -φ, -φ, 0; -(1 + φ), -(1 + φ), -φ, -φ; (1 + 2 * φ), (1 + 2 * φ), (1 + φ), φ]
  rt := ![0, 1, 2, 3]
  ct := ![26, 27, 28, 29]

/-- The 44 records of the objects table, in order. -/
noncomputable def blocks : List Block :=
  [blk1, blk2, blk3, blk4, blk5, blk6, blk7, blk8, blk9, blk10, blk11, blk12, blk13, blk14, blk15, blk16, blk17, blk18, blk19, blk20, blk21, blk22, blk23, blk24, blk25, blk26, blk27, blk28, blk29, blk30, blk31, blk32, blk33, blk34, blk35, blk36, blk37, blk38, blk39, blk40, blk41, blk42, blk43, blk44]

/-- The statement: -/
def LocalSign44 : Prop :=
  ∀ B ∈ blocks, ∀ u v : ℤ → ℝ × ℝ, Admissible B u v → 0 < F B u v

end LS44

/-! ## Shared lemmas (proof part; nothing here is in the statement) -/

namespace LS44

open Real

/-- The four-vector identity: `Δ_{ik;jl} = w_ij w_kl - w_il w_kj`. -/
lemma Δ_eq (u v : ℤ → ℝ × ℝ) (i k j l : ℤ) :
    Δ u v i k j l = w u v i j * w u v k l - w u v i l * w u v k j := by
  simp only [Δ, w, br]; ring

/-- Rank two: the antisymmetrizer of three columns vanishes. -/
lemma rel_zero (u v : ℤ → ℝ × ℝ) (i1 i2 i3 j1 j2 j3 : ℤ) :
    w u v i1 j1 * w u v i2 j2 * w u v i3 j3 - w u v i1 j1 * w u v i2 j3 * w u v i3 j2
      - w u v i1 j2 * w u v i2 j1 * w u v i3 j3 + w u v i1 j2 * w u v i2 j3 * w u v i3 j1
      + w u v i1 j3 * w u v i2 j1 * w u v i3 j2 - w u v i1 j3 * w u v i2 j2 * w u v i3 j1 = 0 := by
  simp only [w, br]; ring

/-- `S h t > 0` for `0 < t < h`. -/
lemma S_pos {h : ℕ} {t : ℤ} (h0 : 0 < t) (h1 : t < (h : ℤ)) : 0 < S h t := by
  unfold S
  have hh : (0 : ℝ) < h := by exact_mod_cast (show (0 : ℤ) < h by omega)
  have ht : (0 : ℝ) < t := by exact_mod_cast h0
  have ht' : (t : ℝ) < h := by exact_mod_cast h1
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hh]; nlinarith [Real.pi_pos]

/-- `X h = 2 cos(π/h)`. -/
noncomputable def X (h : ℕ) : ℝ := 2 * Real.cos (Real.pi / h)

/-- `Cc h t = 2 cos(π t/h)`. -/
noncomputable def Cc (h : ℕ) (t : ℤ) : ℝ := 2 * Real.cos (Real.pi * (t : ℝ) / h)

/-- The sine recurrence `S(t+1) + S(t-1) = X S(t)`. -/
lemma S_rec (h : ℕ) (t : ℤ) :
    S h (t + 1) + S h (t - 1) = X h * S h t := by
  unfold S X
  have e1 : Real.pi * ((t + 1 : ℤ) : ℝ) / h = Real.pi * (t : ℝ) / h + Real.pi / h := by
    push_cast; ring
  have e2 : Real.pi * ((t - 1 : ℤ) : ℝ) / h = Real.pi * (t : ℝ) / h - Real.pi / h := by
    push_cast; ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]; ring

/-- The cosine recurrence `C(t+1) + C(t-1) = 2 cos(π/h) C(t)`, `C t = 2 cos(π t / h)`. -/
lemma C_rec (h : ℕ) (t : ℤ) : Cc h (t + 1) + Cc h (t - 1) = X h * Cc h t := by
  unfold Cc X
  have e1 : Real.pi * ((t + 1 : ℤ) : ℝ) / h = Real.pi * (t : ℝ) / h + Real.pi / h := by
    push_cast; ring
  have e2 : Real.pi * ((t - 1 : ℤ) : ℝ) / h = Real.pi * (t : ℝ) / h - Real.pi / h := by
    push_cast; ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

/-- `D > 0` from `Q > 0`: `w_il w_kj - (1 - 1/κ) w_ij w_kl = Q/κ`. -/
lemma D_pos {h : ℕ} {u v : ℤ → ℝ × ℝ} {i k j l : ℤ} {P : ℝ} (hQ : 0 < Q h u v i k j l)
    (hκ : 0 < κ h i k j l) (hP : 1 - 1 / κ h i k j l = P) :
    0 < w u v i l * w u v k j - P * (w u v i j * w u v k l) := by
  rw [← hP]
  have e : w u v i l * w u v k j - (1 - 1 / κ h i k j l) * (w u v i j * w u v k l)
      = Q h u v i k j l / κ h i k j l := by
    unfold Q; rw [Δ_eq]; field_simp; ring
  rw [e]; positivity

/-- `κ > 0` on a rectangle. -/
lemma κ_pos {h : ℕ} {i k j l : ℤ} (h1 : i < k) (h2 : k < j) (h3 : j < l) (h4 : l ≤ i + h + 1) :
    0 < κ h i k j l := by
  unfold κ
  have a := S_pos (h := h) (t := j - i - 1) (by omega) (by omega)
  have b := S_pos (h := h) (t := l - k - 1) (by omega) (by omega)
  have c := S_pos (h := h) (t := k - i) (by omega) (by omega)
  have d := S_pos (h := h) (t := l - j) (by omega) (by omega)
  positivity

/-- The value of `1 - 1/κ` from the reduced sine values. -/
lemma q_val {h : ℕ} {i k j l : ℤ} {σ sa sb sc sd P : ℝ} (hσ : 0 < σ)
    (r1 : i < k) (r2 : k < j) (r3 : j < l) (r4 : l ≤ i + h + 1)
    (ha : S h (j - i - 1) = σ * sa) (hb : S h (l - k - 1) = σ * sb)
    (hc : S h (k - i) = σ * sc) (hd : S h (l - j) = σ * sd)
    (hP : sa * sb - sc * sd = P * (sa * sb)) : 1 - 1 / κ h i k j l = P := by
  have pa := S_pos (h := h) (t := j - i - 1) (by omega) (by omega)
  have pb := S_pos (h := h) (t := l - k - 1) (by omega) (by omega)
  have pc := S_pos (h := h) (t := k - i) (by omega) (by omega)
  have pd := S_pos (h := h) (t := l - j) (by omega) (by omega)
  rw [ha] at pa; rw [hb] at pb; rw [hc] at pc; rw [hd] at pd
  have qa : 0 < sa := pos_of_mul_pos_right pa hσ.le
  have qb : 0 < sb := pos_of_mul_pos_right pb hσ.le
  have qc : 0 < sc := pos_of_mul_pos_right pc hσ.le
  have qd : 0 < sd := pos_of_mul_pos_right pd hσ.le
  have hP' : P = (sa * sb - sc * sd) / (sa * sb) := by
    field_simp; linarith [hP]
  unfold κ; rw [ha, hb, hc, hd, hP']
  field_simp

/-- Horner evaluation of a rational coefficient list (constant term first). -/
noncomputable def hor : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => (a : ℝ) + x * hor l x

/-- Interval Horner bounds for `x ∈ [lo, hi]`, `lo ≥ 0`. -/
def hb (lo hi : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | a :: l => (a + min (lo * (hb lo hi l).1) (hi * (hb lo hi l).1),
               a + max (lo * (hb lo hi l).2) (hi * (hb lo hi l).2))

lemma hor_bounds (lo hi : ℚ) (x : ℝ) (h0 : 0 ≤ lo) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    ∀ l : List ℚ, ((hb lo hi l).1 : ℝ) ≤ hor l x ∧ hor l x ≤ ((hb lo hi l).2 : ℝ)
  | [] => by simp [hb, hor]
  | a :: l => by
    obtain ⟨ih1, ih2⟩ := hor_bounds lo hi x h0 h1 h2 l
    have hx0 : (0 : ℝ) ≤ x := le_trans (by exact_mod_cast h0) h1
    simp only [hb, hor] at *
    set L := (hb lo hi l).1
    set U := (hb lo hi l).2
    set A := hor l x
    have hlo : (lo : ℝ) ≤ hi := le_trans h1 h2
    constructor
    · have : min ((lo : ℝ) * L) (hi * L) ≤ x * A := by
        rcases le_total 0 (L : ℝ) with hL | hL
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · exact le_trans (min_le_right _ _) (by nlinarith)
      have e : ((a + min (lo * L) (hi * L) : ℚ) : ℝ) = (a : ℝ) + min ((lo : ℝ) * L) (hi * L) := by
        rw [Rat.cast_add, Rat.cast_min, Rat.cast_mul, Rat.cast_mul]
      rw [e]; linarith
    · have : x * A ≤ max ((lo : ℝ) * U) (hi * U) := by
        rcases le_total 0 (U : ℝ) with hU | hU
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · exact le_trans (by nlinarith) (le_max_left _ _)
      have e : ((a + max (lo * U) (hi * U) : ℚ) : ℝ) = (a : ℝ) + max ((lo : ℝ) * U) (hi * U) := by
        rw [Rat.cast_add, Rat.cast_max, Rat.cast_mul, Rat.cast_mul]
      rw [e]; linarith

lemma hor_pos {lo hi : ℚ} {x : ℝ} (h0 : 0 ≤ lo) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) {l : List ℚ}
    (hl : 0 < (hb lo hi l).1) : 0 < hor l x :=
  lt_of_lt_of_le (by exact_mod_cast hl) (hor_bounds lo hi x h0 h1 h2 l).1

/-! Leibniz expansions of 4x4, 5x5 and 6x6 determinants. -/

set_option maxHeartbeats 4000000 in
lemma det4 (M : Matrix (Fin 4) (Fin 4) ℝ) : M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 := by
  rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

set_option maxHeartbeats 4000000 in
lemma det5 (M : Matrix (Fin 5) (Fin 5) ℝ) : M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 * M 4 4 - M 0 0 * M 1 1 * M 2 2 * M 3 4 * M 4 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 * M 4 4 + M 0 0 * M 1 1 * M 2 3 * M 3 4 * M 4 2 + M 0 0 * M 1 1 * M 2 4 * M 3 2 * M 4 3 - M 0 0 * M 1 1 * M 2 4 * M 3 3 * M 4 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 * M 4 4 + M 0 0 * M 1 2 * M 2 1 * M 3 4 * M 4 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 * M 4 4 - M 0 0 * M 1 2 * M 2 3 * M 3 4 * M 4 1 - M 0 0 * M 1 2 * M 2 4 * M 3 1 * M 4 3 + M 0 0 * M 1 2 * M 2 4 * M 3 3 * M 4 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 * M 4 4 - M 0 0 * M 1 3 * M 2 1 * M 3 4 * M 4 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 * M 4 4 + M 0 0 * M 1 3 * M 2 2 * M 3 4 * M 4 1 + M 0 0 * M 1 3 * M 2 4 * M 3 1 * M 4 2 - M 0 0 * M 1 3 * M 2 4 * M 3 2 * M 4 1 - M 0 0 * M 1 4 * M 2 1 * M 3 2 * M 4 3 + M 0 0 * M 1 4 * M 2 1 * M 3 3 * M 4 2 + M 0 0 * M 1 4 * M 2 2 * M 3 1 * M 4 3 - M 0 0 * M 1 4 * M 2 2 * M 3 3 * M 4 1 - M 0 0 * M 1 4 * M 2 3 * M 3 1 * M 4 2 + M 0 0 * M 1 4 * M 2 3 * M 3 2 * M 4 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 * M 4 4 + M 0 1 * M 1 0 * M 2 2 * M 3 4 * M 4 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 * M 4 4 - M 0 1 * M 1 0 * M 2 3 * M 3 4 * M 4 2 - M 0 1 * M 1 0 * M 2 4 * M 3 2 * M 4 3 + M 0 1 * M 1 0 * M 2 4 * M 3 3 * M 4 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 * M 4 4 - M 0 1 * M 1 2 * M 2 0 * M 3 4 * M 4 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 * M 4 4 + M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 0 + M 0 1 * M 1 2 * M 2 4 * M 3 0 * M 4 3 - M 0 1 * M 1 2 * M 2 4 * M 3 3 * M 4 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 * M 4 4 + M 0 1 * M 1 3 * M 2 0 * M 3 4 * M 4 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 * M 4 4 - M 0 1 * M 1 3 * M 2 2 * M 3 4 * M 4 0 - M 0 1 * M 1 3 * M 2 4 * M 3 0 * M 4 2 + M 0 1 * M 1 3 * M 2 4 * M 3 2 * M 4 0 + M 0 1 * M 1 4 * M 2 0 * M 3 2 * M 4 3 - M 0 1 * M 1 4 * M 2 0 * M 3 3 * M 4 2 - M 0 1 * M 1 4 * M 2 2 * M 3 0 * M 4 3 + M 0 1 * M 1 4 * M 2 2 * M 3 3 * M 4 0 + M 0 1 * M 1 4 * M 2 3 * M 3 0 * M 4 2 - M 0 1 * M 1 4 * M 2 3 * M 3 2 * M 4 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 * M 4 4 - M 0 2 * M 1 0 * M 2 1 * M 3 4 * M 4 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 * M 4 4 + M 0 2 * M 1 0 * M 2 3 * M 3 4 * M 4 1 + M 0 2 * M 1 0 * M 2 4 * M 3 1 * M 4 3 - M 0 2 * M 1 0 * M 2 4 * M 3 3 * M 4 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 * M 4 4 + M 0 2 * M 1 1 * M 2 0 * M 3 4 * M 4 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 * M 4 4 - M 0 2 * M 1 1 * M 2 3 * M 3 4 * M 4 0 - M 0 2 * M 1 1 * M 2 4 * M 3 0 * M 4 3 + M 0 2 * M 1 1 * M 2 4 * M 3 3 * M 4 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 * M 4 4 - M 0 2 * M 1 3 * M 2 0 * M 3 4 * M 4 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 * M 4 4 + M 0 2 * M 1 3 * M 2 1 * M 3 4 * M 4 0 + M 0 2 * M 1 3 * M 2 4 * M 3 0 * M 4 1 - M 0 2 * M 1 3 * M 2 4 * M 3 1 * M 4 0 - M 0 2 * M 1 4 * M 2 0 * M 3 1 * M 4 3 + M 0 2 * M 1 4 * M 2 0 * M 3 3 * M 4 1 + M 0 2 * M 1 4 * M 2 1 * M 3 0 * M 4 3 - M 0 2 * M 1 4 * M 2 1 * M 3 3 * M 4 0 - M 0 2 * M 1 4 * M 2 3 * M 3 0 * M 4 1 + M 0 2 * M 1 4 * M 2 3 * M 3 1 * M 4 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 * M 4 4 + M 0 3 * M 1 0 * M 2 1 * M 3 4 * M 4 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 * M 4 4 - M 0 3 * M 1 0 * M 2 2 * M 3 4 * M 4 1 - M 0 3 * M 1 0 * M 2 4 * M 3 1 * M 4 2 + M 0 3 * M 1 0 * M 2 4 * M 3 2 * M 4 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 * M 4 4 - M 0 3 * M 1 1 * M 2 0 * M 3 4 * M 4 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 * M 4 4 + M 0 3 * M 1 1 * M 2 2 * M 3 4 * M 4 0 + M 0 3 * M 1 1 * M 2 4 * M 3 0 * M 4 2 - M 0 3 * M 1 1 * M 2 4 * M 3 2 * M 4 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 * M 4 4 + M 0 3 * M 1 2 * M 2 0 * M 3 4 * M 4 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 * M 4 4 - M 0 3 * M 1 2 * M 2 1 * M 3 4 * M 4 0 - M 0 3 * M 1 2 * M 2 4 * M 3 0 * M 4 1 + M 0 3 * M 1 2 * M 2 4 * M 3 1 * M 4 0 + M 0 3 * M 1 4 * M 2 0 * M 3 1 * M 4 2 - M 0 3 * M 1 4 * M 2 0 * M 3 2 * M 4 1 - M 0 3 * M 1 4 * M 2 1 * M 3 0 * M 4 2 + M 0 3 * M 1 4 * M 2 1 * M 3 2 * M 4 0 + M 0 3 * M 1 4 * M 2 2 * M 3 0 * M 4 1 - M 0 3 * M 1 4 * M 2 2 * M 3 1 * M 4 0 + M 0 4 * M 1 0 * M 2 1 * M 3 2 * M 4 3 - M 0 4 * M 1 0 * M 2 1 * M 3 3 * M 4 2 - M 0 4 * M 1 0 * M 2 2 * M 3 1 * M 4 3 + M 0 4 * M 1 0 * M 2 2 * M 3 3 * M 4 1 + M 0 4 * M 1 0 * M 2 3 * M 3 1 * M 4 2 - M 0 4 * M 1 0 * M 2 3 * M 3 2 * M 4 1 - M 0 4 * M 1 1 * M 2 0 * M 3 2 * M 4 3 + M 0 4 * M 1 1 * M 2 0 * M 3 3 * M 4 2 + M 0 4 * M 1 1 * M 2 2 * M 3 0 * M 4 3 - M 0 4 * M 1 1 * M 2 2 * M 3 3 * M 4 0 - M 0 4 * M 1 1 * M 2 3 * M 3 0 * M 4 2 + M 0 4 * M 1 1 * M 2 3 * M 3 2 * M 4 0 + M 0 4 * M 1 2 * M 2 0 * M 3 1 * M 4 3 - M 0 4 * M 1 2 * M 2 0 * M 3 3 * M 4 1 - M 0 4 * M 1 2 * M 2 1 * M 3 0 * M 4 3 + M 0 4 * M 1 2 * M 2 1 * M 3 3 * M 4 0 + M 0 4 * M 1 2 * M 2 3 * M 3 0 * M 4 1 - M 0 4 * M 1 2 * M 2 3 * M 3 1 * M 4 0 - M 0 4 * M 1 3 * M 2 0 * M 3 1 * M 4 2 + M 0 4 * M 1 3 * M 2 0 * M 3 2 * M 4 1 + M 0 4 * M 1 3 * M 2 1 * M 3 0 * M 4 2 - M 0 4 * M 1 3 * M 2 1 * M 3 2 * M 4 0 - M 0 4 * M 1 3 * M 2 2 * M 3 0 * M 4 1 + M 0 4 * M 1 3 * M 2 2 * M 3 1 * M 4 0 := by
  rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_five, det4]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma det6 (M : Matrix (Fin 6) (Fin 6) ℝ) : M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 * M 4 4 * M 5 5 - M 0 0 * M 1 1 * M 2 2 * M 3 3 * M 4 5 * M 5 4 - M 0 0 * M 1 1 * M 2 2 * M 3 4 * M 4 3 * M 5 5 + M 0 0 * M 1 1 * M 2 2 * M 3 4 * M 4 5 * M 5 3 + M 0 0 * M 1 1 * M 2 2 * M 3 5 * M 4 3 * M 5 4 - M 0 0 * M 1 1 * M 2 2 * M 3 5 * M 4 4 * M 5 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 * M 4 4 * M 5 5 + M 0 0 * M 1 1 * M 2 3 * M 3 2 * M 4 5 * M 5 4 + M 0 0 * M 1 1 * M 2 3 * M 3 4 * M 4 2 * M 5 5 - M 0 0 * M 1 1 * M 2 3 * M 3 4 * M 4 5 * M 5 2 - M 0 0 * M 1 1 * M 2 3 * M 3 5 * M 4 2 * M 5 4 + M 0 0 * M 1 1 * M 2 3 * M 3 5 * M 4 4 * M 5 2 + M 0 0 * M 1 1 * M 2 4 * M 3 2 * M 4 3 * M 5 5 - M 0 0 * M 1 1 * M 2 4 * M 3 2 * M 4 5 * M 5 3 - M 0 0 * M 1 1 * M 2 4 * M 3 3 * M 4 2 * M 5 5 + M 0 0 * M 1 1 * M 2 4 * M 3 3 * M 4 5 * M 5 2 + M 0 0 * M 1 1 * M 2 4 * M 3 5 * M 4 2 * M 5 3 - M 0 0 * M 1 1 * M 2 4 * M 3 5 * M 4 3 * M 5 2 - M 0 0 * M 1 1 * M 2 5 * M 3 2 * M 4 3 * M 5 4 + M 0 0 * M 1 1 * M 2 5 * M 3 2 * M 4 4 * M 5 3 + M 0 0 * M 1 1 * M 2 5 * M 3 3 * M 4 2 * M 5 4 - M 0 0 * M 1 1 * M 2 5 * M 3 3 * M 4 4 * M 5 2 - M 0 0 * M 1 1 * M 2 5 * M 3 4 * M 4 2 * M 5 3 + M 0 0 * M 1 1 * M 2 5 * M 3 4 * M 4 3 * M 5 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 * M 4 4 * M 5 5 + M 0 0 * M 1 2 * M 2 1 * M 3 3 * M 4 5 * M 5 4 + M 0 0 * M 1 2 * M 2 1 * M 3 4 * M 4 3 * M 5 5 - M 0 0 * M 1 2 * M 2 1 * M 3 4 * M 4 5 * M 5 3 - M 0 0 * M 1 2 * M 2 1 * M 3 5 * M 4 3 * M 5 4 + M 0 0 * M 1 2 * M 2 1 * M 3 5 * M 4 4 * M 5 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 * M 4 4 * M 5 5 - M 0 0 * M 1 2 * M 2 3 * M 3 1 * M 4 5 * M 5 4 - M 0 0 * M 1 2 * M 2 3 * M 3 4 * M 4 1 * M 5 5 + M 0 0 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 1 + M 0 0 * M 1 2 * M 2 3 * M 3 5 * M 4 1 * M 5 4 - M 0 0 * M 1 2 * M 2 3 * M 3 5 * M 4 4 * M 5 1 - M 0 0 * M 1 2 * M 2 4 * M 3 1 * M 4 3 * M 5 5 + M 0 0 * M 1 2 * M 2 4 * M 3 1 * M 4 5 * M 5 3 + M 0 0 * M 1 2 * M 2 4 * M 3 3 * M 4 1 * M 5 5 - M 0 0 * M 1 2 * M 2 4 * M 3 3 * M 4 5 * M 5 1 - M 0 0 * M 1 2 * M 2 4 * M 3 5 * M 4 1 * M 5 3 + M 0 0 * M 1 2 * M 2 4 * M 3 5 * M 4 3 * M 5 1 + M 0 0 * M 1 2 * M 2 5 * M 3 1 * M 4 3 * M 5 4 - M 0 0 * M 1 2 * M 2 5 * M 3 1 * M 4 4 * M 5 3 - M 0 0 * M 1 2 * M 2 5 * M 3 3 * M 4 1 * M 5 4 + M 0 0 * M 1 2 * M 2 5 * M 3 3 * M 4 4 * M 5 1 + M 0 0 * M 1 2 * M 2 5 * M 3 4 * M 4 1 * M 5 3 - M 0 0 * M 1 2 * M 2 5 * M 3 4 * M 4 3 * M 5 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 * M 4 4 * M 5 5 - M 0 0 * M 1 3 * M 2 1 * M 3 2 * M 4 5 * M 5 4 - M 0 0 * M 1 3 * M 2 1 * M 3 4 * M 4 2 * M 5 5 + M 0 0 * M 1 3 * M 2 1 * M 3 4 * M 4 5 * M 5 2 + M 0 0 * M 1 3 * M 2 1 * M 3 5 * M 4 2 * M 5 4 - M 0 0 * M 1 3 * M 2 1 * M 3 5 * M 4 4 * M 5 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 * M 4 4 * M 5 5 + M 0 0 * M 1 3 * M 2 2 * M 3 1 * M 4 5 * M 5 4 + M 0 0 * M 1 3 * M 2 2 * M 3 4 * M 4 1 * M 5 5 - M 0 0 * M 1 3 * M 2 2 * M 3 4 * M 4 5 * M 5 1 - M 0 0 * M 1 3 * M 2 2 * M 3 5 * M 4 1 * M 5 4 + M 0 0 * M 1 3 * M 2 2 * M 3 5 * M 4 4 * M 5 1 + M 0 0 * M 1 3 * M 2 4 * M 3 1 * M 4 2 * M 5 5 - M 0 0 * M 1 3 * M 2 4 * M 3 1 * M 4 5 * M 5 2 - M 0 0 * M 1 3 * M 2 4 * M 3 2 * M 4 1 * M 5 5 + M 0 0 * M 1 3 * M 2 4 * M 3 2 * M 4 5 * M 5 1 + M 0 0 * M 1 3 * M 2 4 * M 3 5 * M 4 1 * M 5 2 - M 0 0 * M 1 3 * M 2 4 * M 3 5 * M 4 2 * M 5 1 - M 0 0 * M 1 3 * M 2 5 * M 3 1 * M 4 2 * M 5 4 + M 0 0 * M 1 3 * M 2 5 * M 3 1 * M 4 4 * M 5 2 + M 0 0 * M 1 3 * M 2 5 * M 3 2 * M 4 1 * M 5 4 - M 0 0 * M 1 3 * M 2 5 * M 3 2 * M 4 4 * M 5 1 - M 0 0 * M 1 3 * M 2 5 * M 3 4 * M 4 1 * M 5 2 + M 0 0 * M 1 3 * M 2 5 * M 3 4 * M 4 2 * M 5 1 - M 0 0 * M 1 4 * M 2 1 * M 3 2 * M 4 3 * M 5 5 + M 0 0 * M 1 4 * M 2 1 * M 3 2 * M 4 5 * M 5 3 + M 0 0 * M 1 4 * M 2 1 * M 3 3 * M 4 2 * M 5 5 - M 0 0 * M 1 4 * M 2 1 * M 3 3 * M 4 5 * M 5 2 - M 0 0 * M 1 4 * M 2 1 * M 3 5 * M 4 2 * M 5 3 + M 0 0 * M 1 4 * M 2 1 * M 3 5 * M 4 3 * M 5 2 + M 0 0 * M 1 4 * M 2 2 * M 3 1 * M 4 3 * M 5 5 - M 0 0 * M 1 4 * M 2 2 * M 3 1 * M 4 5 * M 5 3 - M 0 0 * M 1 4 * M 2 2 * M 3 3 * M 4 1 * M 5 5 + M 0 0 * M 1 4 * M 2 2 * M 3 3 * M 4 5 * M 5 1 + M 0 0 * M 1 4 * M 2 2 * M 3 5 * M 4 1 * M 5 3 - M 0 0 * M 1 4 * M 2 2 * M 3 5 * M 4 3 * M 5 1 - M 0 0 * M 1 4 * M 2 3 * M 3 1 * M 4 2 * M 5 5 + M 0 0 * M 1 4 * M 2 3 * M 3 1 * M 4 5 * M 5 2 + M 0 0 * M 1 4 * M 2 3 * M 3 2 * M 4 1 * M 5 5 - M 0 0 * M 1 4 * M 2 3 * M 3 2 * M 4 5 * M 5 1 - M 0 0 * M 1 4 * M 2 3 * M 3 5 * M 4 1 * M 5 2 + M 0 0 * M 1 4 * M 2 3 * M 3 5 * M 4 2 * M 5 1 + M 0 0 * M 1 4 * M 2 5 * M 3 1 * M 4 2 * M 5 3 - M 0 0 * M 1 4 * M 2 5 * M 3 1 * M 4 3 * M 5 2 - M 0 0 * M 1 4 * M 2 5 * M 3 2 * M 4 1 * M 5 3 + M 0 0 * M 1 4 * M 2 5 * M 3 2 * M 4 3 * M 5 1 + M 0 0 * M 1 4 * M 2 5 * M 3 3 * M 4 1 * M 5 2 - M 0 0 * M 1 4 * M 2 5 * M 3 3 * M 4 2 * M 5 1 + M 0 0 * M 1 5 * M 2 1 * M 3 2 * M 4 3 * M 5 4 - M 0 0 * M 1 5 * M 2 1 * M 3 2 * M 4 4 * M 5 3 - M 0 0 * M 1 5 * M 2 1 * M 3 3 * M 4 2 * M 5 4 + M 0 0 * M 1 5 * M 2 1 * M 3 3 * M 4 4 * M 5 2 + M 0 0 * M 1 5 * M 2 1 * M 3 4 * M 4 2 * M 5 3 - M 0 0 * M 1 5 * M 2 1 * M 3 4 * M 4 3 * M 5 2 - M 0 0 * M 1 5 * M 2 2 * M 3 1 * M 4 3 * M 5 4 + M 0 0 * M 1 5 * M 2 2 * M 3 1 * M 4 4 * M 5 3 + M 0 0 * M 1 5 * M 2 2 * M 3 3 * M 4 1 * M 5 4 - M 0 0 * M 1 5 * M 2 2 * M 3 3 * M 4 4 * M 5 1 - M 0 0 * M 1 5 * M 2 2 * M 3 4 * M 4 1 * M 5 3 + M 0 0 * M 1 5 * M 2 2 * M 3 4 * M 4 3 * M 5 1 + M 0 0 * M 1 5 * M 2 3 * M 3 1 * M 4 2 * M 5 4 - M 0 0 * M 1 5 * M 2 3 * M 3 1 * M 4 4 * M 5 2 - M 0 0 * M 1 5 * M 2 3 * M 3 2 * M 4 1 * M 5 4 + M 0 0 * M 1 5 * M 2 3 * M 3 2 * M 4 4 * M 5 1 + M 0 0 * M 1 5 * M 2 3 * M 3 4 * M 4 1 * M 5 2 - M 0 0 * M 1 5 * M 2 3 * M 3 4 * M 4 2 * M 5 1 - M 0 0 * M 1 5 * M 2 4 * M 3 1 * M 4 2 * M 5 3 + M 0 0 * M 1 5 * M 2 4 * M 3 1 * M 4 3 * M 5 2 + M 0 0 * M 1 5 * M 2 4 * M 3 2 * M 4 1 * M 5 3 - M 0 0 * M 1 5 * M 2 4 * M 3 2 * M 4 3 * M 5 1 - M 0 0 * M 1 5 * M 2 4 * M 3 3 * M 4 1 * M 5 2 + M 0 0 * M 1 5 * M 2 4 * M 3 3 * M 4 2 * M 5 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 * M 4 4 * M 5 5 + M 0 1 * M 1 0 * M 2 2 * M 3 3 * M 4 5 * M 5 4 + M 0 1 * M 1 0 * M 2 2 * M 3 4 * M 4 3 * M 5 5 - M 0 1 * M 1 0 * M 2 2 * M 3 4 * M 4 5 * M 5 3 - M 0 1 * M 1 0 * M 2 2 * M 3 5 * M 4 3 * M 5 4 + M 0 1 * M 1 0 * M 2 2 * M 3 5 * M 4 4 * M 5 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 * M 4 4 * M 5 5 - M 0 1 * M 1 0 * M 2 3 * M 3 2 * M 4 5 * M 5 4 - M 0 1 * M 1 0 * M 2 3 * M 3 4 * M 4 2 * M 5 5 + M 0 1 * M 1 0 * M 2 3 * M 3 4 * M 4 5 * M 5 2 + M 0 1 * M 1 0 * M 2 3 * M 3 5 * M 4 2 * M 5 4 - M 0 1 * M 1 0 * M 2 3 * M 3 5 * M 4 4 * M 5 2 - M 0 1 * M 1 0 * M 2 4 * M 3 2 * M 4 3 * M 5 5 + M 0 1 * M 1 0 * M 2 4 * M 3 2 * M 4 5 * M 5 3 + M 0 1 * M 1 0 * M 2 4 * M 3 3 * M 4 2 * M 5 5 - M 0 1 * M 1 0 * M 2 4 * M 3 3 * M 4 5 * M 5 2 - M 0 1 * M 1 0 * M 2 4 * M 3 5 * M 4 2 * M 5 3 + M 0 1 * M 1 0 * M 2 4 * M 3 5 * M 4 3 * M 5 2 + M 0 1 * M 1 0 * M 2 5 * M 3 2 * M 4 3 * M 5 4 - M 0 1 * M 1 0 * M 2 5 * M 3 2 * M 4 4 * M 5 3 - M 0 1 * M 1 0 * M 2 5 * M 3 3 * M 4 2 * M 5 4 + M 0 1 * M 1 0 * M 2 5 * M 3 3 * M 4 4 * M 5 2 + M 0 1 * M 1 0 * M 2 5 * M 3 4 * M 4 2 * M 5 3 - M 0 1 * M 1 0 * M 2 5 * M 3 4 * M 4 3 * M 5 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 * M 4 4 * M 5 5 - M 0 1 * M 1 2 * M 2 0 * M 3 3 * M 4 5 * M 5 4 - M 0 1 * M 1 2 * M 2 0 * M 3 4 * M 4 3 * M 5 5 + M 0 1 * M 1 2 * M 2 0 * M 3 4 * M 4 5 * M 5 3 + M 0 1 * M 1 2 * M 2 0 * M 3 5 * M 4 3 * M 5 4 - M 0 1 * M 1 2 * M 2 0 * M 3 5 * M 4 4 * M 5 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 * M 4 4 * M 5 5 + M 0 1 * M 1 2 * M 2 3 * M 3 0 * M 4 5 * M 5 4 + M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 0 * M 5 5 - M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 5 * M 5 0 - M 0 1 * M 1 2 * M 2 3 * M 3 5 * M 4 0 * M 5 4 + M 0 1 * M 1 2 * M 2 3 * M 3 5 * M 4 4 * M 5 0 + M 0 1 * M 1 2 * M 2 4 * M 3 0 * M 4 3 * M 5 5 - M 0 1 * M 1 2 * M 2 4 * M 3 0 * M 4 5 * M 5 3 - M 0 1 * M 1 2 * M 2 4 * M 3 3 * M 4 0 * M 5 5 + M 0 1 * M 1 2 * M 2 4 * M 3 3 * M 4 5 * M 5 0 + M 0 1 * M 1 2 * M 2 4 * M 3 5 * M 4 0 * M 5 3 - M 0 1 * M 1 2 * M 2 4 * M 3 5 * M 4 3 * M 5 0 - M 0 1 * M 1 2 * M 2 5 * M 3 0 * M 4 3 * M 5 4 + M 0 1 * M 1 2 * M 2 5 * M 3 0 * M 4 4 * M 5 3 + M 0 1 * M 1 2 * M 2 5 * M 3 3 * M 4 0 * M 5 4 - M 0 1 * M 1 2 * M 2 5 * M 3 3 * M 4 4 * M 5 0 - M 0 1 * M 1 2 * M 2 5 * M 3 4 * M 4 0 * M 5 3 + M 0 1 * M 1 2 * M 2 5 * M 3 4 * M 4 3 * M 5 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 * M 4 4 * M 5 5 + M 0 1 * M 1 3 * M 2 0 * M 3 2 * M 4 5 * M 5 4 + M 0 1 * M 1 3 * M 2 0 * M 3 4 * M 4 2 * M 5 5 - M 0 1 * M 1 3 * M 2 0 * M 3 4 * M 4 5 * M 5 2 - M 0 1 * M 1 3 * M 2 0 * M 3 5 * M 4 2 * M 5 4 + M 0 1 * M 1 3 * M 2 0 * M 3 5 * M 4 4 * M 5 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 * M 4 4 * M 5 5 - M 0 1 * M 1 3 * M 2 2 * M 3 0 * M 4 5 * M 5 4 - M 0 1 * M 1 3 * M 2 2 * M 3 4 * M 4 0 * M 5 5 + M 0 1 * M 1 3 * M 2 2 * M 3 4 * M 4 5 * M 5 0 + M 0 1 * M 1 3 * M 2 2 * M 3 5 * M 4 0 * M 5 4 - M 0 1 * M 1 3 * M 2 2 * M 3 5 * M 4 4 * M 5 0 - M 0 1 * M 1 3 * M 2 4 * M 3 0 * M 4 2 * M 5 5 + M 0 1 * M 1 3 * M 2 4 * M 3 0 * M 4 5 * M 5 2 + M 0 1 * M 1 3 * M 2 4 * M 3 2 * M 4 0 * M 5 5 - M 0 1 * M 1 3 * M 2 4 * M 3 2 * M 4 5 * M 5 0 - M 0 1 * M 1 3 * M 2 4 * M 3 5 * M 4 0 * M 5 2 + M 0 1 * M 1 3 * M 2 4 * M 3 5 * M 4 2 * M 5 0 + M 0 1 * M 1 3 * M 2 5 * M 3 0 * M 4 2 * M 5 4 - M 0 1 * M 1 3 * M 2 5 * M 3 0 * M 4 4 * M 5 2 - M 0 1 * M 1 3 * M 2 5 * M 3 2 * M 4 0 * M 5 4 + M 0 1 * M 1 3 * M 2 5 * M 3 2 * M 4 4 * M 5 0 + M 0 1 * M 1 3 * M 2 5 * M 3 4 * M 4 0 * M 5 2 - M 0 1 * M 1 3 * M 2 5 * M 3 4 * M 4 2 * M 5 0 + M 0 1 * M 1 4 * M 2 0 * M 3 2 * M 4 3 * M 5 5 - M 0 1 * M 1 4 * M 2 0 * M 3 2 * M 4 5 * M 5 3 - M 0 1 * M 1 4 * M 2 0 * M 3 3 * M 4 2 * M 5 5 + M 0 1 * M 1 4 * M 2 0 * M 3 3 * M 4 5 * M 5 2 + M 0 1 * M 1 4 * M 2 0 * M 3 5 * M 4 2 * M 5 3 - M 0 1 * M 1 4 * M 2 0 * M 3 5 * M 4 3 * M 5 2 - M 0 1 * M 1 4 * M 2 2 * M 3 0 * M 4 3 * M 5 5 + M 0 1 * M 1 4 * M 2 2 * M 3 0 * M 4 5 * M 5 3 + M 0 1 * M 1 4 * M 2 2 * M 3 3 * M 4 0 * M 5 5 - M 0 1 * M 1 4 * M 2 2 * M 3 3 * M 4 5 * M 5 0 - M 0 1 * M 1 4 * M 2 2 * M 3 5 * M 4 0 * M 5 3 + M 0 1 * M 1 4 * M 2 2 * M 3 5 * M 4 3 * M 5 0 + M 0 1 * M 1 4 * M 2 3 * M 3 0 * M 4 2 * M 5 5 - M 0 1 * M 1 4 * M 2 3 * M 3 0 * M 4 5 * M 5 2 - M 0 1 * M 1 4 * M 2 3 * M 3 2 * M 4 0 * M 5 5 + M 0 1 * M 1 4 * M 2 3 * M 3 2 * M 4 5 * M 5 0 + M 0 1 * M 1 4 * M 2 3 * M 3 5 * M 4 0 * M 5 2 - M 0 1 * M 1 4 * M 2 3 * M 3 5 * M 4 2 * M 5 0 - M 0 1 * M 1 4 * M 2 5 * M 3 0 * M 4 2 * M 5 3 + M 0 1 * M 1 4 * M 2 5 * M 3 0 * M 4 3 * M 5 2 + M 0 1 * M 1 4 * M 2 5 * M 3 2 * M 4 0 * M 5 3 - M 0 1 * M 1 4 * M 2 5 * M 3 2 * M 4 3 * M 5 0 - M 0 1 * M 1 4 * M 2 5 * M 3 3 * M 4 0 * M 5 2 + M 0 1 * M 1 4 * M 2 5 * M 3 3 * M 4 2 * M 5 0 - M 0 1 * M 1 5 * M 2 0 * M 3 2 * M 4 3 * M 5 4 + M 0 1 * M 1 5 * M 2 0 * M 3 2 * M 4 4 * M 5 3 + M 0 1 * M 1 5 * M 2 0 * M 3 3 * M 4 2 * M 5 4 - M 0 1 * M 1 5 * M 2 0 * M 3 3 * M 4 4 * M 5 2 - M 0 1 * M 1 5 * M 2 0 * M 3 4 * M 4 2 * M 5 3 + M 0 1 * M 1 5 * M 2 0 * M 3 4 * M 4 3 * M 5 2 + M 0 1 * M 1 5 * M 2 2 * M 3 0 * M 4 3 * M 5 4 - M 0 1 * M 1 5 * M 2 2 * M 3 0 * M 4 4 * M 5 3 - M 0 1 * M 1 5 * M 2 2 * M 3 3 * M 4 0 * M 5 4 + M 0 1 * M 1 5 * M 2 2 * M 3 3 * M 4 4 * M 5 0 + M 0 1 * M 1 5 * M 2 2 * M 3 4 * M 4 0 * M 5 3 - M 0 1 * M 1 5 * M 2 2 * M 3 4 * M 4 3 * M 5 0 - M 0 1 * M 1 5 * M 2 3 * M 3 0 * M 4 2 * M 5 4 + M 0 1 * M 1 5 * M 2 3 * M 3 0 * M 4 4 * M 5 2 + M 0 1 * M 1 5 * M 2 3 * M 3 2 * M 4 0 * M 5 4 - M 0 1 * M 1 5 * M 2 3 * M 3 2 * M 4 4 * M 5 0 - M 0 1 * M 1 5 * M 2 3 * M 3 4 * M 4 0 * M 5 2 + M 0 1 * M 1 5 * M 2 3 * M 3 4 * M 4 2 * M 5 0 + M 0 1 * M 1 5 * M 2 4 * M 3 0 * M 4 2 * M 5 3 - M 0 1 * M 1 5 * M 2 4 * M 3 0 * M 4 3 * M 5 2 - M 0 1 * M 1 5 * M 2 4 * M 3 2 * M 4 0 * M 5 3 + M 0 1 * M 1 5 * M 2 4 * M 3 2 * M 4 3 * M 5 0 + M 0 1 * M 1 5 * M 2 4 * M 3 3 * M 4 0 * M 5 2 - M 0 1 * M 1 5 * M 2 4 * M 3 3 * M 4 2 * M 5 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 * M 4 4 * M 5 5 - M 0 2 * M 1 0 * M 2 1 * M 3 3 * M 4 5 * M 5 4 - M 0 2 * M 1 0 * M 2 1 * M 3 4 * M 4 3 * M 5 5 + M 0 2 * M 1 0 * M 2 1 * M 3 4 * M 4 5 * M 5 3 + M 0 2 * M 1 0 * M 2 1 * M 3 5 * M 4 3 * M 5 4 - M 0 2 * M 1 0 * M 2 1 * M 3 5 * M 4 4 * M 5 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 * M 4 4 * M 5 5 + M 0 2 * M 1 0 * M 2 3 * M 3 1 * M 4 5 * M 5 4 + M 0 2 * M 1 0 * M 2 3 * M 3 4 * M 4 1 * M 5 5 - M 0 2 * M 1 0 * M 2 3 * M 3 4 * M 4 5 * M 5 1 - M 0 2 * M 1 0 * M 2 3 * M 3 5 * M 4 1 * M 5 4 + M 0 2 * M 1 0 * M 2 3 * M 3 5 * M 4 4 * M 5 1 + M 0 2 * M 1 0 * M 2 4 * M 3 1 * M 4 3 * M 5 5 - M 0 2 * M 1 0 * M 2 4 * M 3 1 * M 4 5 * M 5 3 - M 0 2 * M 1 0 * M 2 4 * M 3 3 * M 4 1 * M 5 5 + M 0 2 * M 1 0 * M 2 4 * M 3 3 * M 4 5 * M 5 1 + M 0 2 * M 1 0 * M 2 4 * M 3 5 * M 4 1 * M 5 3 - M 0 2 * M 1 0 * M 2 4 * M 3 5 * M 4 3 * M 5 1 - M 0 2 * M 1 0 * M 2 5 * M 3 1 * M 4 3 * M 5 4 + M 0 2 * M 1 0 * M 2 5 * M 3 1 * M 4 4 * M 5 3 + M 0 2 * M 1 0 * M 2 5 * M 3 3 * M 4 1 * M 5 4 - M 0 2 * M 1 0 * M 2 5 * M 3 3 * M 4 4 * M 5 1 - M 0 2 * M 1 0 * M 2 5 * M 3 4 * M 4 1 * M 5 3 + M 0 2 * M 1 0 * M 2 5 * M 3 4 * M 4 3 * M 5 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 * M 4 4 * M 5 5 + M 0 2 * M 1 1 * M 2 0 * M 3 3 * M 4 5 * M 5 4 + M 0 2 * M 1 1 * M 2 0 * M 3 4 * M 4 3 * M 5 5 - M 0 2 * M 1 1 * M 2 0 * M 3 4 * M 4 5 * M 5 3 - M 0 2 * M 1 1 * M 2 0 * M 3 5 * M 4 3 * M 5 4 + M 0 2 * M 1 1 * M 2 0 * M 3 5 * M 4 4 * M 5 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 * M 4 4 * M 5 5 - M 0 2 * M 1 1 * M 2 3 * M 3 0 * M 4 5 * M 5 4 - M 0 2 * M 1 1 * M 2 3 * M 3 4 * M 4 0 * M 5 5 + M 0 2 * M 1 1 * M 2 3 * M 3 4 * M 4 5 * M 5 0 + M 0 2 * M 1 1 * M 2 3 * M 3 5 * M 4 0 * M 5 4 - M 0 2 * M 1 1 * M 2 3 * M 3 5 * M 4 4 * M 5 0 - M 0 2 * M 1 1 * M 2 4 * M 3 0 * M 4 3 * M 5 5 + M 0 2 * M 1 1 * M 2 4 * M 3 0 * M 4 5 * M 5 3 + M 0 2 * M 1 1 * M 2 4 * M 3 3 * M 4 0 * M 5 5 - M 0 2 * M 1 1 * M 2 4 * M 3 3 * M 4 5 * M 5 0 - M 0 2 * M 1 1 * M 2 4 * M 3 5 * M 4 0 * M 5 3 + M 0 2 * M 1 1 * M 2 4 * M 3 5 * M 4 3 * M 5 0 + M 0 2 * M 1 1 * M 2 5 * M 3 0 * M 4 3 * M 5 4 - M 0 2 * M 1 1 * M 2 5 * M 3 0 * M 4 4 * M 5 3 - M 0 2 * M 1 1 * M 2 5 * M 3 3 * M 4 0 * M 5 4 + M 0 2 * M 1 1 * M 2 5 * M 3 3 * M 4 4 * M 5 0 + M 0 2 * M 1 1 * M 2 5 * M 3 4 * M 4 0 * M 5 3 - M 0 2 * M 1 1 * M 2 5 * M 3 4 * M 4 3 * M 5 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 * M 4 4 * M 5 5 - M 0 2 * M 1 3 * M 2 0 * M 3 1 * M 4 5 * M 5 4 - M 0 2 * M 1 3 * M 2 0 * M 3 4 * M 4 1 * M 5 5 + M 0 2 * M 1 3 * M 2 0 * M 3 4 * M 4 5 * M 5 1 + M 0 2 * M 1 3 * M 2 0 * M 3 5 * M 4 1 * M 5 4 - M 0 2 * M 1 3 * M 2 0 * M 3 5 * M 4 4 * M 5 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 * M 4 4 * M 5 5 + M 0 2 * M 1 3 * M 2 1 * M 3 0 * M 4 5 * M 5 4 + M 0 2 * M 1 3 * M 2 1 * M 3 4 * M 4 0 * M 5 5 - M 0 2 * M 1 3 * M 2 1 * M 3 4 * M 4 5 * M 5 0 - M 0 2 * M 1 3 * M 2 1 * M 3 5 * M 4 0 * M 5 4 + M 0 2 * M 1 3 * M 2 1 * M 3 5 * M 4 4 * M 5 0 + M 0 2 * M 1 3 * M 2 4 * M 3 0 * M 4 1 * M 5 5 - M 0 2 * M 1 3 * M 2 4 * M 3 0 * M 4 5 * M 5 1 - M 0 2 * M 1 3 * M 2 4 * M 3 1 * M 4 0 * M 5 5 + M 0 2 * M 1 3 * M 2 4 * M 3 1 * M 4 5 * M 5 0 + M 0 2 * M 1 3 * M 2 4 * M 3 5 * M 4 0 * M 5 1 - M 0 2 * M 1 3 * M 2 4 * M 3 5 * M 4 1 * M 5 0 - M 0 2 * M 1 3 * M 2 5 * M 3 0 * M 4 1 * M 5 4 + M 0 2 * M 1 3 * M 2 5 * M 3 0 * M 4 4 * M 5 1 + M 0 2 * M 1 3 * M 2 5 * M 3 1 * M 4 0 * M 5 4 - M 0 2 * M 1 3 * M 2 5 * M 3 1 * M 4 4 * M 5 0 - M 0 2 * M 1 3 * M 2 5 * M 3 4 * M 4 0 * M 5 1 + M 0 2 * M 1 3 * M 2 5 * M 3 4 * M 4 1 * M 5 0 - M 0 2 * M 1 4 * M 2 0 * M 3 1 * M 4 3 * M 5 5 + M 0 2 * M 1 4 * M 2 0 * M 3 1 * M 4 5 * M 5 3 + M 0 2 * M 1 4 * M 2 0 * M 3 3 * M 4 1 * M 5 5 - M 0 2 * M 1 4 * M 2 0 * M 3 3 * M 4 5 * M 5 1 - M 0 2 * M 1 4 * M 2 0 * M 3 5 * M 4 1 * M 5 3 + M 0 2 * M 1 4 * M 2 0 * M 3 5 * M 4 3 * M 5 1 + M 0 2 * M 1 4 * M 2 1 * M 3 0 * M 4 3 * M 5 5 - M 0 2 * M 1 4 * M 2 1 * M 3 0 * M 4 5 * M 5 3 - M 0 2 * M 1 4 * M 2 1 * M 3 3 * M 4 0 * M 5 5 + M 0 2 * M 1 4 * M 2 1 * M 3 3 * M 4 5 * M 5 0 + M 0 2 * M 1 4 * M 2 1 * M 3 5 * M 4 0 * M 5 3 - M 0 2 * M 1 4 * M 2 1 * M 3 5 * M 4 3 * M 5 0 - M 0 2 * M 1 4 * M 2 3 * M 3 0 * M 4 1 * M 5 5 + M 0 2 * M 1 4 * M 2 3 * M 3 0 * M 4 5 * M 5 1 + M 0 2 * M 1 4 * M 2 3 * M 3 1 * M 4 0 * M 5 5 - M 0 2 * M 1 4 * M 2 3 * M 3 1 * M 4 5 * M 5 0 - M 0 2 * M 1 4 * M 2 3 * M 3 5 * M 4 0 * M 5 1 + M 0 2 * M 1 4 * M 2 3 * M 3 5 * M 4 1 * M 5 0 + M 0 2 * M 1 4 * M 2 5 * M 3 0 * M 4 1 * M 5 3 - M 0 2 * M 1 4 * M 2 5 * M 3 0 * M 4 3 * M 5 1 - M 0 2 * M 1 4 * M 2 5 * M 3 1 * M 4 0 * M 5 3 + M 0 2 * M 1 4 * M 2 5 * M 3 1 * M 4 3 * M 5 0 + M 0 2 * M 1 4 * M 2 5 * M 3 3 * M 4 0 * M 5 1 - M 0 2 * M 1 4 * M 2 5 * M 3 3 * M 4 1 * M 5 0 + M 0 2 * M 1 5 * M 2 0 * M 3 1 * M 4 3 * M 5 4 - M 0 2 * M 1 5 * M 2 0 * M 3 1 * M 4 4 * M 5 3 - M 0 2 * M 1 5 * M 2 0 * M 3 3 * M 4 1 * M 5 4 + M 0 2 * M 1 5 * M 2 0 * M 3 3 * M 4 4 * M 5 1 + M 0 2 * M 1 5 * M 2 0 * M 3 4 * M 4 1 * M 5 3 - M 0 2 * M 1 5 * M 2 0 * M 3 4 * M 4 3 * M 5 1 - M 0 2 * M 1 5 * M 2 1 * M 3 0 * M 4 3 * M 5 4 + M 0 2 * M 1 5 * M 2 1 * M 3 0 * M 4 4 * M 5 3 + M 0 2 * M 1 5 * M 2 1 * M 3 3 * M 4 0 * M 5 4 - M 0 2 * M 1 5 * M 2 1 * M 3 3 * M 4 4 * M 5 0 - M 0 2 * M 1 5 * M 2 1 * M 3 4 * M 4 0 * M 5 3 + M 0 2 * M 1 5 * M 2 1 * M 3 4 * M 4 3 * M 5 0 + M 0 2 * M 1 5 * M 2 3 * M 3 0 * M 4 1 * M 5 4 - M 0 2 * M 1 5 * M 2 3 * M 3 0 * M 4 4 * M 5 1 - M 0 2 * M 1 5 * M 2 3 * M 3 1 * M 4 0 * M 5 4 + M 0 2 * M 1 5 * M 2 3 * M 3 1 * M 4 4 * M 5 0 + M 0 2 * M 1 5 * M 2 3 * M 3 4 * M 4 0 * M 5 1 - M 0 2 * M 1 5 * M 2 3 * M 3 4 * M 4 1 * M 5 0 - M 0 2 * M 1 5 * M 2 4 * M 3 0 * M 4 1 * M 5 3 + M 0 2 * M 1 5 * M 2 4 * M 3 0 * M 4 3 * M 5 1 + M 0 2 * M 1 5 * M 2 4 * M 3 1 * M 4 0 * M 5 3 - M 0 2 * M 1 5 * M 2 4 * M 3 1 * M 4 3 * M 5 0 - M 0 2 * M 1 5 * M 2 4 * M 3 3 * M 4 0 * M 5 1 + M 0 2 * M 1 5 * M 2 4 * M 3 3 * M 4 1 * M 5 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 * M 4 4 * M 5 5 + M 0 3 * M 1 0 * M 2 1 * M 3 2 * M 4 5 * M 5 4 + M 0 3 * M 1 0 * M 2 1 * M 3 4 * M 4 2 * M 5 5 - M 0 3 * M 1 0 * M 2 1 * M 3 4 * M 4 5 * M 5 2 - M 0 3 * M 1 0 * M 2 1 * M 3 5 * M 4 2 * M 5 4 + M 0 3 * M 1 0 * M 2 1 * M 3 5 * M 4 4 * M 5 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 * M 4 4 * M 5 5 - M 0 3 * M 1 0 * M 2 2 * M 3 1 * M 4 5 * M 5 4 - M 0 3 * M 1 0 * M 2 2 * M 3 4 * M 4 1 * M 5 5 + M 0 3 * M 1 0 * M 2 2 * M 3 4 * M 4 5 * M 5 1 + M 0 3 * M 1 0 * M 2 2 * M 3 5 * M 4 1 * M 5 4 - M 0 3 * M 1 0 * M 2 2 * M 3 5 * M 4 4 * M 5 1 - M 0 3 * M 1 0 * M 2 4 * M 3 1 * M 4 2 * M 5 5 + M 0 3 * M 1 0 * M 2 4 * M 3 1 * M 4 5 * M 5 2 + M 0 3 * M 1 0 * M 2 4 * M 3 2 * M 4 1 * M 5 5 - M 0 3 * M 1 0 * M 2 4 * M 3 2 * M 4 5 * M 5 1 - M 0 3 * M 1 0 * M 2 4 * M 3 5 * M 4 1 * M 5 2 + M 0 3 * M 1 0 * M 2 4 * M 3 5 * M 4 2 * M 5 1 + M 0 3 * M 1 0 * M 2 5 * M 3 1 * M 4 2 * M 5 4 - M 0 3 * M 1 0 * M 2 5 * M 3 1 * M 4 4 * M 5 2 - M 0 3 * M 1 0 * M 2 5 * M 3 2 * M 4 1 * M 5 4 + M 0 3 * M 1 0 * M 2 5 * M 3 2 * M 4 4 * M 5 1 + M 0 3 * M 1 0 * M 2 5 * M 3 4 * M 4 1 * M 5 2 - M 0 3 * M 1 0 * M 2 5 * M 3 4 * M 4 2 * M 5 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 * M 4 4 * M 5 5 - M 0 3 * M 1 1 * M 2 0 * M 3 2 * M 4 5 * M 5 4 - M 0 3 * M 1 1 * M 2 0 * M 3 4 * M 4 2 * M 5 5 + M 0 3 * M 1 1 * M 2 0 * M 3 4 * M 4 5 * M 5 2 + M 0 3 * M 1 1 * M 2 0 * M 3 5 * M 4 2 * M 5 4 - M 0 3 * M 1 1 * M 2 0 * M 3 5 * M 4 4 * M 5 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 * M 4 4 * M 5 5 + M 0 3 * M 1 1 * M 2 2 * M 3 0 * M 4 5 * M 5 4 + M 0 3 * M 1 1 * M 2 2 * M 3 4 * M 4 0 * M 5 5 - M 0 3 * M 1 1 * M 2 2 * M 3 4 * M 4 5 * M 5 0 - M 0 3 * M 1 1 * M 2 2 * M 3 5 * M 4 0 * M 5 4 + M 0 3 * M 1 1 * M 2 2 * M 3 5 * M 4 4 * M 5 0 + M 0 3 * M 1 1 * M 2 4 * M 3 0 * M 4 2 * M 5 5 - M 0 3 * M 1 1 * M 2 4 * M 3 0 * M 4 5 * M 5 2 - M 0 3 * M 1 1 * M 2 4 * M 3 2 * M 4 0 * M 5 5 + M 0 3 * M 1 1 * M 2 4 * M 3 2 * M 4 5 * M 5 0 + M 0 3 * M 1 1 * M 2 4 * M 3 5 * M 4 0 * M 5 2 - M 0 3 * M 1 1 * M 2 4 * M 3 5 * M 4 2 * M 5 0 - M 0 3 * M 1 1 * M 2 5 * M 3 0 * M 4 2 * M 5 4 + M 0 3 * M 1 1 * M 2 5 * M 3 0 * M 4 4 * M 5 2 + M 0 3 * M 1 1 * M 2 5 * M 3 2 * M 4 0 * M 5 4 - M 0 3 * M 1 1 * M 2 5 * M 3 2 * M 4 4 * M 5 0 - M 0 3 * M 1 1 * M 2 5 * M 3 4 * M 4 0 * M 5 2 + M 0 3 * M 1 1 * M 2 5 * M 3 4 * M 4 2 * M 5 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 * M 4 4 * M 5 5 + M 0 3 * M 1 2 * M 2 0 * M 3 1 * M 4 5 * M 5 4 + M 0 3 * M 1 2 * M 2 0 * M 3 4 * M 4 1 * M 5 5 - M 0 3 * M 1 2 * M 2 0 * M 3 4 * M 4 5 * M 5 1 - M 0 3 * M 1 2 * M 2 0 * M 3 5 * M 4 1 * M 5 4 + M 0 3 * M 1 2 * M 2 0 * M 3 5 * M 4 4 * M 5 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 * M 4 4 * M 5 5 - M 0 3 * M 1 2 * M 2 1 * M 3 0 * M 4 5 * M 5 4 - M 0 3 * M 1 2 * M 2 1 * M 3 4 * M 4 0 * M 5 5 + M 0 3 * M 1 2 * M 2 1 * M 3 4 * M 4 5 * M 5 0 + M 0 3 * M 1 2 * M 2 1 * M 3 5 * M 4 0 * M 5 4 - M 0 3 * M 1 2 * M 2 1 * M 3 5 * M 4 4 * M 5 0 - M 0 3 * M 1 2 * M 2 4 * M 3 0 * M 4 1 * M 5 5 + M 0 3 * M 1 2 * M 2 4 * M 3 0 * M 4 5 * M 5 1 + M 0 3 * M 1 2 * M 2 4 * M 3 1 * M 4 0 * M 5 5 - M 0 3 * M 1 2 * M 2 4 * M 3 1 * M 4 5 * M 5 0 - M 0 3 * M 1 2 * M 2 4 * M 3 5 * M 4 0 * M 5 1 + M 0 3 * M 1 2 * M 2 4 * M 3 5 * M 4 1 * M 5 0 + M 0 3 * M 1 2 * M 2 5 * M 3 0 * M 4 1 * M 5 4 - M 0 3 * M 1 2 * M 2 5 * M 3 0 * M 4 4 * M 5 1 - M 0 3 * M 1 2 * M 2 5 * M 3 1 * M 4 0 * M 5 4 + M 0 3 * M 1 2 * M 2 5 * M 3 1 * M 4 4 * M 5 0 + M 0 3 * M 1 2 * M 2 5 * M 3 4 * M 4 0 * M 5 1 - M 0 3 * M 1 2 * M 2 5 * M 3 4 * M 4 1 * M 5 0 + M 0 3 * M 1 4 * M 2 0 * M 3 1 * M 4 2 * M 5 5 - M 0 3 * M 1 4 * M 2 0 * M 3 1 * M 4 5 * M 5 2 - M 0 3 * M 1 4 * M 2 0 * M 3 2 * M 4 1 * M 5 5 + M 0 3 * M 1 4 * M 2 0 * M 3 2 * M 4 5 * M 5 1 + M 0 3 * M 1 4 * M 2 0 * M 3 5 * M 4 1 * M 5 2 - M 0 3 * M 1 4 * M 2 0 * M 3 5 * M 4 2 * M 5 1 - M 0 3 * M 1 4 * M 2 1 * M 3 0 * M 4 2 * M 5 5 + M 0 3 * M 1 4 * M 2 1 * M 3 0 * M 4 5 * M 5 2 + M 0 3 * M 1 4 * M 2 1 * M 3 2 * M 4 0 * M 5 5 - M 0 3 * M 1 4 * M 2 1 * M 3 2 * M 4 5 * M 5 0 - M 0 3 * M 1 4 * M 2 1 * M 3 5 * M 4 0 * M 5 2 + M 0 3 * M 1 4 * M 2 1 * M 3 5 * M 4 2 * M 5 0 + M 0 3 * M 1 4 * M 2 2 * M 3 0 * M 4 1 * M 5 5 - M 0 3 * M 1 4 * M 2 2 * M 3 0 * M 4 5 * M 5 1 - M 0 3 * M 1 4 * M 2 2 * M 3 1 * M 4 0 * M 5 5 + M 0 3 * M 1 4 * M 2 2 * M 3 1 * M 4 5 * M 5 0 + M 0 3 * M 1 4 * M 2 2 * M 3 5 * M 4 0 * M 5 1 - M 0 3 * M 1 4 * M 2 2 * M 3 5 * M 4 1 * M 5 0 - M 0 3 * M 1 4 * M 2 5 * M 3 0 * M 4 1 * M 5 2 + M 0 3 * M 1 4 * M 2 5 * M 3 0 * M 4 2 * M 5 1 + M 0 3 * M 1 4 * M 2 5 * M 3 1 * M 4 0 * M 5 2 - M 0 3 * M 1 4 * M 2 5 * M 3 1 * M 4 2 * M 5 0 - M 0 3 * M 1 4 * M 2 5 * M 3 2 * M 4 0 * M 5 1 + M 0 3 * M 1 4 * M 2 5 * M 3 2 * M 4 1 * M 5 0 - M 0 3 * M 1 5 * M 2 0 * M 3 1 * M 4 2 * M 5 4 + M 0 3 * M 1 5 * M 2 0 * M 3 1 * M 4 4 * M 5 2 + M 0 3 * M 1 5 * M 2 0 * M 3 2 * M 4 1 * M 5 4 - M 0 3 * M 1 5 * M 2 0 * M 3 2 * M 4 4 * M 5 1 - M 0 3 * M 1 5 * M 2 0 * M 3 4 * M 4 1 * M 5 2 + M 0 3 * M 1 5 * M 2 0 * M 3 4 * M 4 2 * M 5 1 + M 0 3 * M 1 5 * M 2 1 * M 3 0 * M 4 2 * M 5 4 - M 0 3 * M 1 5 * M 2 1 * M 3 0 * M 4 4 * M 5 2 - M 0 3 * M 1 5 * M 2 1 * M 3 2 * M 4 0 * M 5 4 + M 0 3 * M 1 5 * M 2 1 * M 3 2 * M 4 4 * M 5 0 + M 0 3 * M 1 5 * M 2 1 * M 3 4 * M 4 0 * M 5 2 - M 0 3 * M 1 5 * M 2 1 * M 3 4 * M 4 2 * M 5 0 - M 0 3 * M 1 5 * M 2 2 * M 3 0 * M 4 1 * M 5 4 + M 0 3 * M 1 5 * M 2 2 * M 3 0 * M 4 4 * M 5 1 + M 0 3 * M 1 5 * M 2 2 * M 3 1 * M 4 0 * M 5 4 - M 0 3 * M 1 5 * M 2 2 * M 3 1 * M 4 4 * M 5 0 - M 0 3 * M 1 5 * M 2 2 * M 3 4 * M 4 0 * M 5 1 + M 0 3 * M 1 5 * M 2 2 * M 3 4 * M 4 1 * M 5 0 + M 0 3 * M 1 5 * M 2 4 * M 3 0 * M 4 1 * M 5 2 - M 0 3 * M 1 5 * M 2 4 * M 3 0 * M 4 2 * M 5 1 - M 0 3 * M 1 5 * M 2 4 * M 3 1 * M 4 0 * M 5 2 + M 0 3 * M 1 5 * M 2 4 * M 3 1 * M 4 2 * M 5 0 + M 0 3 * M 1 5 * M 2 4 * M 3 2 * M 4 0 * M 5 1 - M 0 3 * M 1 5 * M 2 4 * M 3 2 * M 4 1 * M 5 0 + M 0 4 * M 1 0 * M 2 1 * M 3 2 * M 4 3 * M 5 5 - M 0 4 * M 1 0 * M 2 1 * M 3 2 * M 4 5 * M 5 3 - M 0 4 * M 1 0 * M 2 1 * M 3 3 * M 4 2 * M 5 5 + M 0 4 * M 1 0 * M 2 1 * M 3 3 * M 4 5 * M 5 2 + M 0 4 * M 1 0 * M 2 1 * M 3 5 * M 4 2 * M 5 3 - M 0 4 * M 1 0 * M 2 1 * M 3 5 * M 4 3 * M 5 2 - M 0 4 * M 1 0 * M 2 2 * M 3 1 * M 4 3 * M 5 5 + M 0 4 * M 1 0 * M 2 2 * M 3 1 * M 4 5 * M 5 3 + M 0 4 * M 1 0 * M 2 2 * M 3 3 * M 4 1 * M 5 5 - M 0 4 * M 1 0 * M 2 2 * M 3 3 * M 4 5 * M 5 1 - M 0 4 * M 1 0 * M 2 2 * M 3 5 * M 4 1 * M 5 3 + M 0 4 * M 1 0 * M 2 2 * M 3 5 * M 4 3 * M 5 1 + M 0 4 * M 1 0 * M 2 3 * M 3 1 * M 4 2 * M 5 5 - M 0 4 * M 1 0 * M 2 3 * M 3 1 * M 4 5 * M 5 2 - M 0 4 * M 1 0 * M 2 3 * M 3 2 * M 4 1 * M 5 5 + M 0 4 * M 1 0 * M 2 3 * M 3 2 * M 4 5 * M 5 1 + M 0 4 * M 1 0 * M 2 3 * M 3 5 * M 4 1 * M 5 2 - M 0 4 * M 1 0 * M 2 3 * M 3 5 * M 4 2 * M 5 1 - M 0 4 * M 1 0 * M 2 5 * M 3 1 * M 4 2 * M 5 3 + M 0 4 * M 1 0 * M 2 5 * M 3 1 * M 4 3 * M 5 2 + M 0 4 * M 1 0 * M 2 5 * M 3 2 * M 4 1 * M 5 3 - M 0 4 * M 1 0 * M 2 5 * M 3 2 * M 4 3 * M 5 1 - M 0 4 * M 1 0 * M 2 5 * M 3 3 * M 4 1 * M 5 2 + M 0 4 * M 1 0 * M 2 5 * M 3 3 * M 4 2 * M 5 1 - M 0 4 * M 1 1 * M 2 0 * M 3 2 * M 4 3 * M 5 5 + M 0 4 * M 1 1 * M 2 0 * M 3 2 * M 4 5 * M 5 3 + M 0 4 * M 1 1 * M 2 0 * M 3 3 * M 4 2 * M 5 5 - M 0 4 * M 1 1 * M 2 0 * M 3 3 * M 4 5 * M 5 2 - M 0 4 * M 1 1 * M 2 0 * M 3 5 * M 4 2 * M 5 3 + M 0 4 * M 1 1 * M 2 0 * M 3 5 * M 4 3 * M 5 2 + M 0 4 * M 1 1 * M 2 2 * M 3 0 * M 4 3 * M 5 5 - M 0 4 * M 1 1 * M 2 2 * M 3 0 * M 4 5 * M 5 3 - M 0 4 * M 1 1 * M 2 2 * M 3 3 * M 4 0 * M 5 5 + M 0 4 * M 1 1 * M 2 2 * M 3 3 * M 4 5 * M 5 0 + M 0 4 * M 1 1 * M 2 2 * M 3 5 * M 4 0 * M 5 3 - M 0 4 * M 1 1 * M 2 2 * M 3 5 * M 4 3 * M 5 0 - M 0 4 * M 1 1 * M 2 3 * M 3 0 * M 4 2 * M 5 5 + M 0 4 * M 1 1 * M 2 3 * M 3 0 * M 4 5 * M 5 2 + M 0 4 * M 1 1 * M 2 3 * M 3 2 * M 4 0 * M 5 5 - M 0 4 * M 1 1 * M 2 3 * M 3 2 * M 4 5 * M 5 0 - M 0 4 * M 1 1 * M 2 3 * M 3 5 * M 4 0 * M 5 2 + M 0 4 * M 1 1 * M 2 3 * M 3 5 * M 4 2 * M 5 0 + M 0 4 * M 1 1 * M 2 5 * M 3 0 * M 4 2 * M 5 3 - M 0 4 * M 1 1 * M 2 5 * M 3 0 * M 4 3 * M 5 2 - M 0 4 * M 1 1 * M 2 5 * M 3 2 * M 4 0 * M 5 3 + M 0 4 * M 1 1 * M 2 5 * M 3 2 * M 4 3 * M 5 0 + M 0 4 * M 1 1 * M 2 5 * M 3 3 * M 4 0 * M 5 2 - M 0 4 * M 1 1 * M 2 5 * M 3 3 * M 4 2 * M 5 0 + M 0 4 * M 1 2 * M 2 0 * M 3 1 * M 4 3 * M 5 5 - M 0 4 * M 1 2 * M 2 0 * M 3 1 * M 4 5 * M 5 3 - M 0 4 * M 1 2 * M 2 0 * M 3 3 * M 4 1 * M 5 5 + M 0 4 * M 1 2 * M 2 0 * M 3 3 * M 4 5 * M 5 1 + M 0 4 * M 1 2 * M 2 0 * M 3 5 * M 4 1 * M 5 3 - M 0 4 * M 1 2 * M 2 0 * M 3 5 * M 4 3 * M 5 1 - M 0 4 * M 1 2 * M 2 1 * M 3 0 * M 4 3 * M 5 5 + M 0 4 * M 1 2 * M 2 1 * M 3 0 * M 4 5 * M 5 3 + M 0 4 * M 1 2 * M 2 1 * M 3 3 * M 4 0 * M 5 5 - M 0 4 * M 1 2 * M 2 1 * M 3 3 * M 4 5 * M 5 0 - M 0 4 * M 1 2 * M 2 1 * M 3 5 * M 4 0 * M 5 3 + M 0 4 * M 1 2 * M 2 1 * M 3 5 * M 4 3 * M 5 0 + M 0 4 * M 1 2 * M 2 3 * M 3 0 * M 4 1 * M 5 5 - M 0 4 * M 1 2 * M 2 3 * M 3 0 * M 4 5 * M 5 1 - M 0 4 * M 1 2 * M 2 3 * M 3 1 * M 4 0 * M 5 5 + M 0 4 * M 1 2 * M 2 3 * M 3 1 * M 4 5 * M 5 0 + M 0 4 * M 1 2 * M 2 3 * M 3 5 * M 4 0 * M 5 1 - M 0 4 * M 1 2 * M 2 3 * M 3 5 * M 4 1 * M 5 0 - M 0 4 * M 1 2 * M 2 5 * M 3 0 * M 4 1 * M 5 3 + M 0 4 * M 1 2 * M 2 5 * M 3 0 * M 4 3 * M 5 1 + M 0 4 * M 1 2 * M 2 5 * M 3 1 * M 4 0 * M 5 3 - M 0 4 * M 1 2 * M 2 5 * M 3 1 * M 4 3 * M 5 0 - M 0 4 * M 1 2 * M 2 5 * M 3 3 * M 4 0 * M 5 1 + M 0 4 * M 1 2 * M 2 5 * M 3 3 * M 4 1 * M 5 0 - M 0 4 * M 1 3 * M 2 0 * M 3 1 * M 4 2 * M 5 5 + M 0 4 * M 1 3 * M 2 0 * M 3 1 * M 4 5 * M 5 2 + M 0 4 * M 1 3 * M 2 0 * M 3 2 * M 4 1 * M 5 5 - M 0 4 * M 1 3 * M 2 0 * M 3 2 * M 4 5 * M 5 1 - M 0 4 * M 1 3 * M 2 0 * M 3 5 * M 4 1 * M 5 2 + M 0 4 * M 1 3 * M 2 0 * M 3 5 * M 4 2 * M 5 1 + M 0 4 * M 1 3 * M 2 1 * M 3 0 * M 4 2 * M 5 5 - M 0 4 * M 1 3 * M 2 1 * M 3 0 * M 4 5 * M 5 2 - M 0 4 * M 1 3 * M 2 1 * M 3 2 * M 4 0 * M 5 5 + M 0 4 * M 1 3 * M 2 1 * M 3 2 * M 4 5 * M 5 0 + M 0 4 * M 1 3 * M 2 1 * M 3 5 * M 4 0 * M 5 2 - M 0 4 * M 1 3 * M 2 1 * M 3 5 * M 4 2 * M 5 0 - M 0 4 * M 1 3 * M 2 2 * M 3 0 * M 4 1 * M 5 5 + M 0 4 * M 1 3 * M 2 2 * M 3 0 * M 4 5 * M 5 1 + M 0 4 * M 1 3 * M 2 2 * M 3 1 * M 4 0 * M 5 5 - M 0 4 * M 1 3 * M 2 2 * M 3 1 * M 4 5 * M 5 0 - M 0 4 * M 1 3 * M 2 2 * M 3 5 * M 4 0 * M 5 1 + M 0 4 * M 1 3 * M 2 2 * M 3 5 * M 4 1 * M 5 0 + M 0 4 * M 1 3 * M 2 5 * M 3 0 * M 4 1 * M 5 2 - M 0 4 * M 1 3 * M 2 5 * M 3 0 * M 4 2 * M 5 1 - M 0 4 * M 1 3 * M 2 5 * M 3 1 * M 4 0 * M 5 2 + M 0 4 * M 1 3 * M 2 5 * M 3 1 * M 4 2 * M 5 0 + M 0 4 * M 1 3 * M 2 5 * M 3 2 * M 4 0 * M 5 1 - M 0 4 * M 1 3 * M 2 5 * M 3 2 * M 4 1 * M 5 0 + M 0 4 * M 1 5 * M 2 0 * M 3 1 * M 4 2 * M 5 3 - M 0 4 * M 1 5 * M 2 0 * M 3 1 * M 4 3 * M 5 2 - M 0 4 * M 1 5 * M 2 0 * M 3 2 * M 4 1 * M 5 3 + M 0 4 * M 1 5 * M 2 0 * M 3 2 * M 4 3 * M 5 1 + M 0 4 * M 1 5 * M 2 0 * M 3 3 * M 4 1 * M 5 2 - M 0 4 * M 1 5 * M 2 0 * M 3 3 * M 4 2 * M 5 1 - M 0 4 * M 1 5 * M 2 1 * M 3 0 * M 4 2 * M 5 3 + M 0 4 * M 1 5 * M 2 1 * M 3 0 * M 4 3 * M 5 2 + M 0 4 * M 1 5 * M 2 1 * M 3 2 * M 4 0 * M 5 3 - M 0 4 * M 1 5 * M 2 1 * M 3 2 * M 4 3 * M 5 0 - M 0 4 * M 1 5 * M 2 1 * M 3 3 * M 4 0 * M 5 2 + M 0 4 * M 1 5 * M 2 1 * M 3 3 * M 4 2 * M 5 0 + M 0 4 * M 1 5 * M 2 2 * M 3 0 * M 4 1 * M 5 3 - M 0 4 * M 1 5 * M 2 2 * M 3 0 * M 4 3 * M 5 1 - M 0 4 * M 1 5 * M 2 2 * M 3 1 * M 4 0 * M 5 3 + M 0 4 * M 1 5 * M 2 2 * M 3 1 * M 4 3 * M 5 0 + M 0 4 * M 1 5 * M 2 2 * M 3 3 * M 4 0 * M 5 1 - M 0 4 * M 1 5 * M 2 2 * M 3 3 * M 4 1 * M 5 0 - M 0 4 * M 1 5 * M 2 3 * M 3 0 * M 4 1 * M 5 2 + M 0 4 * M 1 5 * M 2 3 * M 3 0 * M 4 2 * M 5 1 + M 0 4 * M 1 5 * M 2 3 * M 3 1 * M 4 0 * M 5 2 - M 0 4 * M 1 5 * M 2 3 * M 3 1 * M 4 2 * M 5 0 - M 0 4 * M 1 5 * M 2 3 * M 3 2 * M 4 0 * M 5 1 + M 0 4 * M 1 5 * M 2 3 * M 3 2 * M 4 1 * M 5 0 - M 0 5 * M 1 0 * M 2 1 * M 3 2 * M 4 3 * M 5 4 + M 0 5 * M 1 0 * M 2 1 * M 3 2 * M 4 4 * M 5 3 + M 0 5 * M 1 0 * M 2 1 * M 3 3 * M 4 2 * M 5 4 - M 0 5 * M 1 0 * M 2 1 * M 3 3 * M 4 4 * M 5 2 - M 0 5 * M 1 0 * M 2 1 * M 3 4 * M 4 2 * M 5 3 + M 0 5 * M 1 0 * M 2 1 * M 3 4 * M 4 3 * M 5 2 + M 0 5 * M 1 0 * M 2 2 * M 3 1 * M 4 3 * M 5 4 - M 0 5 * M 1 0 * M 2 2 * M 3 1 * M 4 4 * M 5 3 - M 0 5 * M 1 0 * M 2 2 * M 3 3 * M 4 1 * M 5 4 + M 0 5 * M 1 0 * M 2 2 * M 3 3 * M 4 4 * M 5 1 + M 0 5 * M 1 0 * M 2 2 * M 3 4 * M 4 1 * M 5 3 - M 0 5 * M 1 0 * M 2 2 * M 3 4 * M 4 3 * M 5 1 - M 0 5 * M 1 0 * M 2 3 * M 3 1 * M 4 2 * M 5 4 + M 0 5 * M 1 0 * M 2 3 * M 3 1 * M 4 4 * M 5 2 + M 0 5 * M 1 0 * M 2 3 * M 3 2 * M 4 1 * M 5 4 - M 0 5 * M 1 0 * M 2 3 * M 3 2 * M 4 4 * M 5 1 - M 0 5 * M 1 0 * M 2 3 * M 3 4 * M 4 1 * M 5 2 + M 0 5 * M 1 0 * M 2 3 * M 3 4 * M 4 2 * M 5 1 + M 0 5 * M 1 0 * M 2 4 * M 3 1 * M 4 2 * M 5 3 - M 0 5 * M 1 0 * M 2 4 * M 3 1 * M 4 3 * M 5 2 - M 0 5 * M 1 0 * M 2 4 * M 3 2 * M 4 1 * M 5 3 + M 0 5 * M 1 0 * M 2 4 * M 3 2 * M 4 3 * M 5 1 + M 0 5 * M 1 0 * M 2 4 * M 3 3 * M 4 1 * M 5 2 - M 0 5 * M 1 0 * M 2 4 * M 3 3 * M 4 2 * M 5 1 + M 0 5 * M 1 1 * M 2 0 * M 3 2 * M 4 3 * M 5 4 - M 0 5 * M 1 1 * M 2 0 * M 3 2 * M 4 4 * M 5 3 - M 0 5 * M 1 1 * M 2 0 * M 3 3 * M 4 2 * M 5 4 + M 0 5 * M 1 1 * M 2 0 * M 3 3 * M 4 4 * M 5 2 + M 0 5 * M 1 1 * M 2 0 * M 3 4 * M 4 2 * M 5 3 - M 0 5 * M 1 1 * M 2 0 * M 3 4 * M 4 3 * M 5 2 - M 0 5 * M 1 1 * M 2 2 * M 3 0 * M 4 3 * M 5 4 + M 0 5 * M 1 1 * M 2 2 * M 3 0 * M 4 4 * M 5 3 + M 0 5 * M 1 1 * M 2 2 * M 3 3 * M 4 0 * M 5 4 - M 0 5 * M 1 1 * M 2 2 * M 3 3 * M 4 4 * M 5 0 - M 0 5 * M 1 1 * M 2 2 * M 3 4 * M 4 0 * M 5 3 + M 0 5 * M 1 1 * M 2 2 * M 3 4 * M 4 3 * M 5 0 + M 0 5 * M 1 1 * M 2 3 * M 3 0 * M 4 2 * M 5 4 - M 0 5 * M 1 1 * M 2 3 * M 3 0 * M 4 4 * M 5 2 - M 0 5 * M 1 1 * M 2 3 * M 3 2 * M 4 0 * M 5 4 + M 0 5 * M 1 1 * M 2 3 * M 3 2 * M 4 4 * M 5 0 + M 0 5 * M 1 1 * M 2 3 * M 3 4 * M 4 0 * M 5 2 - M 0 5 * M 1 1 * M 2 3 * M 3 4 * M 4 2 * M 5 0 - M 0 5 * M 1 1 * M 2 4 * M 3 0 * M 4 2 * M 5 3 + M 0 5 * M 1 1 * M 2 4 * M 3 0 * M 4 3 * M 5 2 + M 0 5 * M 1 1 * M 2 4 * M 3 2 * M 4 0 * M 5 3 - M 0 5 * M 1 1 * M 2 4 * M 3 2 * M 4 3 * M 5 0 - M 0 5 * M 1 1 * M 2 4 * M 3 3 * M 4 0 * M 5 2 + M 0 5 * M 1 1 * M 2 4 * M 3 3 * M 4 2 * M 5 0 - M 0 5 * M 1 2 * M 2 0 * M 3 1 * M 4 3 * M 5 4 + M 0 5 * M 1 2 * M 2 0 * M 3 1 * M 4 4 * M 5 3 + M 0 5 * M 1 2 * M 2 0 * M 3 3 * M 4 1 * M 5 4 - M 0 5 * M 1 2 * M 2 0 * M 3 3 * M 4 4 * M 5 1 - M 0 5 * M 1 2 * M 2 0 * M 3 4 * M 4 1 * M 5 3 + M 0 5 * M 1 2 * M 2 0 * M 3 4 * M 4 3 * M 5 1 + M 0 5 * M 1 2 * M 2 1 * M 3 0 * M 4 3 * M 5 4 - M 0 5 * M 1 2 * M 2 1 * M 3 0 * M 4 4 * M 5 3 - M 0 5 * M 1 2 * M 2 1 * M 3 3 * M 4 0 * M 5 4 + M 0 5 * M 1 2 * M 2 1 * M 3 3 * M 4 4 * M 5 0 + M 0 5 * M 1 2 * M 2 1 * M 3 4 * M 4 0 * M 5 3 - M 0 5 * M 1 2 * M 2 1 * M 3 4 * M 4 3 * M 5 0 - M 0 5 * M 1 2 * M 2 3 * M 3 0 * M 4 1 * M 5 4 + M 0 5 * M 1 2 * M 2 3 * M 3 0 * M 4 4 * M 5 1 + M 0 5 * M 1 2 * M 2 3 * M 3 1 * M 4 0 * M 5 4 - M 0 5 * M 1 2 * M 2 3 * M 3 1 * M 4 4 * M 5 0 - M 0 5 * M 1 2 * M 2 3 * M 3 4 * M 4 0 * M 5 1 + M 0 5 * M 1 2 * M 2 3 * M 3 4 * M 4 1 * M 5 0 + M 0 5 * M 1 2 * M 2 4 * M 3 0 * M 4 1 * M 5 3 - M 0 5 * M 1 2 * M 2 4 * M 3 0 * M 4 3 * M 5 1 - M 0 5 * M 1 2 * M 2 4 * M 3 1 * M 4 0 * M 5 3 + M 0 5 * M 1 2 * M 2 4 * M 3 1 * M 4 3 * M 5 0 + M 0 5 * M 1 2 * M 2 4 * M 3 3 * M 4 0 * M 5 1 - M 0 5 * M 1 2 * M 2 4 * M 3 3 * M 4 1 * M 5 0 + M 0 5 * M 1 3 * M 2 0 * M 3 1 * M 4 2 * M 5 4 - M 0 5 * M 1 3 * M 2 0 * M 3 1 * M 4 4 * M 5 2 - M 0 5 * M 1 3 * M 2 0 * M 3 2 * M 4 1 * M 5 4 + M 0 5 * M 1 3 * M 2 0 * M 3 2 * M 4 4 * M 5 1 + M 0 5 * M 1 3 * M 2 0 * M 3 4 * M 4 1 * M 5 2 - M 0 5 * M 1 3 * M 2 0 * M 3 4 * M 4 2 * M 5 1 - M 0 5 * M 1 3 * M 2 1 * M 3 0 * M 4 2 * M 5 4 + M 0 5 * M 1 3 * M 2 1 * M 3 0 * M 4 4 * M 5 2 + M 0 5 * M 1 3 * M 2 1 * M 3 2 * M 4 0 * M 5 4 - M 0 5 * M 1 3 * M 2 1 * M 3 2 * M 4 4 * M 5 0 - M 0 5 * M 1 3 * M 2 1 * M 3 4 * M 4 0 * M 5 2 + M 0 5 * M 1 3 * M 2 1 * M 3 4 * M 4 2 * M 5 0 + M 0 5 * M 1 3 * M 2 2 * M 3 0 * M 4 1 * M 5 4 - M 0 5 * M 1 3 * M 2 2 * M 3 0 * M 4 4 * M 5 1 - M 0 5 * M 1 3 * M 2 2 * M 3 1 * M 4 0 * M 5 4 + M 0 5 * M 1 3 * M 2 2 * M 3 1 * M 4 4 * M 5 0 + M 0 5 * M 1 3 * M 2 2 * M 3 4 * M 4 0 * M 5 1 - M 0 5 * M 1 3 * M 2 2 * M 3 4 * M 4 1 * M 5 0 - M 0 5 * M 1 3 * M 2 4 * M 3 0 * M 4 1 * M 5 2 + M 0 5 * M 1 3 * M 2 4 * M 3 0 * M 4 2 * M 5 1 + M 0 5 * M 1 3 * M 2 4 * M 3 1 * M 4 0 * M 5 2 - M 0 5 * M 1 3 * M 2 4 * M 3 1 * M 4 2 * M 5 0 - M 0 5 * M 1 3 * M 2 4 * M 3 2 * M 4 0 * M 5 1 + M 0 5 * M 1 3 * M 2 4 * M 3 2 * M 4 1 * M 5 0 - M 0 5 * M 1 4 * M 2 0 * M 3 1 * M 4 2 * M 5 3 + M 0 5 * M 1 4 * M 2 0 * M 3 1 * M 4 3 * M 5 2 + M 0 5 * M 1 4 * M 2 0 * M 3 2 * M 4 1 * M 5 3 - M 0 5 * M 1 4 * M 2 0 * M 3 2 * M 4 3 * M 5 1 - M 0 5 * M 1 4 * M 2 0 * M 3 3 * M 4 1 * M 5 2 + M 0 5 * M 1 4 * M 2 0 * M 3 3 * M 4 2 * M 5 1 + M 0 5 * M 1 4 * M 2 1 * M 3 0 * M 4 2 * M 5 3 - M 0 5 * M 1 4 * M 2 1 * M 3 0 * M 4 3 * M 5 2 - M 0 5 * M 1 4 * M 2 1 * M 3 2 * M 4 0 * M 5 3 + M 0 5 * M 1 4 * M 2 1 * M 3 2 * M 4 3 * M 5 0 + M 0 5 * M 1 4 * M 2 1 * M 3 3 * M 4 0 * M 5 2 - M 0 5 * M 1 4 * M 2 1 * M 3 3 * M 4 2 * M 5 0 - M 0 5 * M 1 4 * M 2 2 * M 3 0 * M 4 1 * M 5 3 + M 0 5 * M 1 4 * M 2 2 * M 3 0 * M 4 3 * M 5 1 + M 0 5 * M 1 4 * M 2 2 * M 3 1 * M 4 0 * M 5 3 - M 0 5 * M 1 4 * M 2 2 * M 3 1 * M 4 3 * M 5 0 - M 0 5 * M 1 4 * M 2 2 * M 3 3 * M 4 0 * M 5 1 + M 0 5 * M 1 4 * M 2 2 * M 3 3 * M 4 1 * M 5 0 + M 0 5 * M 1 4 * M 2 3 * M 3 0 * M 4 1 * M 5 2 - M 0 5 * M 1 4 * M 2 3 * M 3 0 * M 4 2 * M 5 1 - M 0 5 * M 1 4 * M 2 3 * M 3 1 * M 4 0 * M 5 2 + M 0 5 * M 1 4 * M 2 3 * M 3 1 * M 4 2 * M 5 0 + M 0 5 * M 1 4 * M 2 3 * M 3 2 * M 4 0 * M 5 1 - M 0 5 * M 1 4 * M 2 3 * M 3 2 * M 4 1 * M 5 0 := by
  rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_six, det5]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

end LS44

/-! ## Facts for h = 12: X = 2cos(π/12) -/

namespace LS44

lemma H12_C0 : Cc 12 0 = 2 := by simp [Cc]

lemma H12_C1 : Cc 12 1 = X 12 := by simp [Cc, X]

lemma H12_C2 : Cc 12 2 = ((X 12) ^ 2 + (-2 : ℝ)) := by
  have e := C_rec 12 1
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at e
  linear_combination e - H12_C0 + X 12 * H12_C1

lemma H12_sqrt3 : Cc 12 2 = Real.sqrt 3 := by
  unfold Cc
  rw [show Real.pi * ((2 : ℤ) : ℝ) / ((12 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
  ring

lemma H12_ge : (19 / 10 : ℝ) ≤ X 12 := by
  unfold X
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / ((12 : ℕ) : ℝ))
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  push_cast at h1 ⊢
  have h4 : (Real.pi / 12) ^ 2 ≤ (3.15 / 12) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); exact div_le_div_of_nonneg_right h2.le (by norm_num)
  nlinarith

lemma H12_le : X 12 ≤ 2 := by
  unfold X; nlinarith [Real.cos_le_one (Real.pi / ((12 : ℕ) : ℝ))]

lemma H12_min : ((X 12) ^ 4 + (-4 : ℝ) * (X 12) ^ 2 + (1 : ℝ)) = 0 := by
  have e1 := H12_C2
  have e2 := H12_sqrt3
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (((X 12) ^ 2 + (-2 : ℝ)) + Real.sqrt 3) * e2 - (((X 12) ^ 2 + (-2 : ℝ)) + Real.sqrt 3) * e1 + e3

lemma H12_lo : (1931851652578136573499486399457 / 1000000000000000000000000000000 : ℝ) ≤ X 12 := by
  by_contra hlt; push_neg at hlt
  have hg := H12_ge
  have hl := H12_le
  have hq : 0 < ((X 12) + (1931851652578136573499486399457 / 1000000000000000000000000000000 : ℝ)) := by nlinarith
  have hid : (1732050807568877293527446341502801745661844744964517769894849 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((X 12) ^ 2 + (-2 : ℝ)) = ((1931851652578136573499486399457 / 1000000000000000000000000000000 : ℝ) - X 12) * ((X 12) + (1931851652578136573499486399457 / 1000000000000000000000000000000 : ℝ)) := by ring
  have hs : (1732050807568877293527446341502801745661844744964517769894849 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e1 := H12_C2
  have e2 := H12_sqrt3
  nlinarith [mul_pos (sub_pos.mpr hlt) hq]

lemma H12_hi : X 12 ≤ (965925826289068286749743199729 / 500000000000000000000000000000 : ℝ) := by
  by_contra hlt; push_neg at hlt
  have hg := H12_ge
  have hl := H12_le
  have hq : 0 < ((X 12) + (965925826289068286749743199729 / 500000000000000000000000000000 : ℝ)) := by nlinarith
  have hid : ((X 12) ^ 2 + (-2 : ℝ)) - (433012701892219323381861585376666362241750254527879185673441 / 250000000000000000000000000000000000000000000000000000000000 : ℝ) = (X 12 - (965925826289068286749743199729 / 500000000000000000000000000000 : ℝ)) * ((X 12) + (965925826289068286749743199729 / 500000000000000000000000000000 : ℝ)) := by ring
  have hs : Real.sqrt 3 < (433012701892219323381861585376666362241750254527879185673441 / 250000000000000000000000000000000000000000000000000000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 := H12_C2
  have e2 := H12_sqrt3
  nlinarith [mul_pos (sub_pos.mpr hlt) hq]

lemma H12_loq : (((1931851652578136573499486399457 / 1000000000000000000000000000000 : ℚ) : ℚ) : ℝ) ≤ X 12 := by push_cast; exact H12_lo

lemma H12_hiq : X 12 ≤ (((965925826289068286749743199729 / 500000000000000000000000000000 : ℚ) : ℚ) : ℝ) := by push_cast; exact H12_hi

lemma H12_S0 : S 12 0 = S 12 1 * 0 := by simp [S]

lemma H12_S1 : S 12 1 = S 12 1 * 1 := by ring

lemma H12_S2 : S 12 2 = S 12 1 * ((X 12)) := by
  have e := S_rec 12 1
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at e
  linear_combination e - H12_S0 + X 12 * H12_S1 + S 12 1 * 0 * H12_min

lemma H12_S3 : S 12 3 = S 12 1 * ((X 12) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 12 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at e
  linear_combination e - H12_S1 + X 12 * H12_S2 + S 12 1 * 0 * H12_min

lemma H12_S4 : S 12 4 = S 12 1 * ((X 12) ^ 3 + (-2 : ℝ) * (X 12)) := by
  have e := S_rec 12 3
  rw [show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num] at e
  linear_combination e - H12_S2 + X 12 * H12_S3 + S 12 1 * 0 * H12_min

lemma H12_S5 : S 12 5 = S 12 1 * ((X 12) ^ 2) := by
  have e := S_rec 12 4
  rw [show (4 : ℤ) + 1 = 5 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num] at e
  linear_combination e - H12_S3 + X 12 * H12_S4 + S 12 1 * (1 : ℝ) * H12_min

lemma H12_S6 : S 12 6 = S 12 1 * ((2 : ℝ) * (X 12)) := by
  have e := S_rec 12 5
  rw [show (5 : ℤ) + 1 = 6 by norm_num, show (5 : ℤ) - 1 = 4 by norm_num] at e
  linear_combination e - H12_S4 + X 12 * H12_S5 + S 12 1 * 0 * H12_min

lemma H12_S7 : S 12 7 = S 12 1 * ((X 12) ^ 2) := by
  have e := S_rec 12 6
  rw [show (6 : ℤ) + 1 = 7 by norm_num, show (6 : ℤ) - 1 = 5 by norm_num] at e
  linear_combination e - H12_S5 + X 12 * H12_S6 + S 12 1 * 0 * H12_min

lemma H12_S8 : S 12 8 = S 12 1 * ((X 12) ^ 3 + (-2 : ℝ) * (X 12)) := by
  have e := S_rec 12 7
  rw [show (7 : ℤ) + 1 = 8 by norm_num, show (7 : ℤ) - 1 = 6 by norm_num] at e
  linear_combination e - H12_S6 + X 12 * H12_S7 + S 12 1 * 0 * H12_min

lemma H12_S9 : S 12 9 = S 12 1 * ((X 12) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 12 8
  rw [show (8 : ℤ) + 1 = 9 by norm_num, show (8 : ℤ) - 1 = 7 by norm_num] at e
  linear_combination e - H12_S7 + X 12 * H12_S8 + S 12 1 * (1 : ℝ) * H12_min

lemma H12_S10 : S 12 10 = S 12 1 * ((X 12)) := by
  have e := S_rec 12 9
  rw [show (9 : ℤ) + 1 = 10 by norm_num, show (9 : ℤ) - 1 = 8 by norm_num] at e
  linear_combination e - H12_S8 + X 12 * H12_S9 + S 12 1 * 0 * H12_min

lemma H12_S11 : S 12 11 = S 12 1 * (1 : ℝ) := by
  have e := S_rec 12 10
  rw [show (10 : ℤ) + 1 = 11 by norm_num, show (10 : ℤ) - 1 = 9 by norm_num] at e
  linear_combination e - H12_S9 + X 12 * H12_S10 + S 12 1 * 0 * H12_min

lemma H12_S12 : S 12 12 = S 12 1 * 0 := by
  have e := S_rec 12 11
  rw [show (11 : ℤ) + 1 = 12 by norm_num, show (11 : ℤ) - 1 = 10 by norm_num] at e
  linear_combination e - H12_S10 + X 12 * H12_S11 + S 12 1 * 0 * H12_min

end LS44

/-! ## Facts for h = 18: X = 2cos(π/18) -/

namespace LS44

lemma H18_C0 : Cc 18 0 = 2 := by simp [Cc]

lemma H18_C1 : Cc 18 1 = X 18 := by simp [Cc, X]

lemma H18_C2 : Cc 18 2 = ((X 18) ^ 2 + (-2 : ℝ)) := by
  have e := C_rec 18 1
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at e
  linear_combination e - H18_C0 + X 18 * H18_C1

lemma H18_C3 : Cc 18 3 = ((X 18) ^ 3 + (-3 : ℝ) * (X 18)) := by
  have e := C_rec 18 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at e
  linear_combination e - H18_C1 + X 18 * H18_C2

lemma H18_sqrt3 : Cc 18 3 = Real.sqrt 3 := by
  unfold Cc
  rw [show Real.pi * ((3 : ℤ) : ℝ) / ((18 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
  ring

lemma H18_ge : (19 / 10 : ℝ) ≤ X 18 := by
  unfold X
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / ((18 : ℕ) : ℝ))
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  push_cast at h1 ⊢
  have h4 : (Real.pi / 18) ^ 2 ≤ (3.15 / 18) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); exact div_le_div_of_nonneg_right h2.le (by norm_num)
  nlinarith

lemma H18_le : X 18 ≤ 2 := by
  unfold X; nlinarith [Real.cos_le_one (Real.pi / ((18 : ℕ) : ℝ))]

lemma H18_min : ((X 18) ^ 6 + (-6 : ℝ) * (X 18) ^ 4 + (9 : ℝ) * (X 18) ^ 2 + (-3 : ℝ)) = 0 := by
  have e1 := H18_C3
  have e2 := H18_sqrt3
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (((X 18) ^ 3 + (-3 : ℝ) * (X 18)) + Real.sqrt 3) * e2 - (((X 18) ^ 3 + (-3 : ℝ) * (X 18)) + Real.sqrt 3) * e1 + e3

lemma H18_lo : (1969615506024416118733486049179 / 1000000000000000000000000000000 : ℝ) ≤ X 18 := by
  by_contra hlt; push_neg at hlt
  have hg := H18_ge
  have hl := H18_le
  have hq : 0 < ((X 18) ^ 2 + (1969615506024416118733486049179 / 1000000000000000000000000000000 : ℝ) * (X 18) + (879385241571816768108218554649281627542218318584218406574041 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by nlinarith
  have hid : (1732050807568877293527446341505474775601177812323590675883610066756248472610482053830762339 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((X 18) ^ 3 + (-3 : ℝ) * (X 18)) = ((1969615506024416118733486049179 / 1000000000000000000000000000000 : ℝ) - X 18) * ((X 18) ^ 2 + (1969615506024416118733486049179 / 1000000000000000000000000000000 : ℝ) * (X 18) + (879385241571816768108218554649281627542218318584218406574041 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by ring
  have hs : (1732050807568877293527446341505474775601177812323590675883610066756248472610482053830762339 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e1 := H18_C3
  have e2 := H18_sqrt3
  nlinarith [mul_pos (sub_pos.mpr hlt) hq]

lemma H18_hi : X 18 ≤ (98480775301220805936674302459 / 50000000000000000000000000000 : ℝ) := by
  by_contra hlt; push_neg at hlt
  have hg := H18_ge
  have hl := H18_le
  have hq : 0 < ((X 18) ^ 2 + (98480775301220805936674302459 / 50000000000000000000000000000 : ℝ) * (X 18) + (2198463103929541920270546386633052146385667877054213446681 / 2500000000000000000000000000000000000000000000000000000000 : ℝ)) := by nlinarith
  have hid : ((X 18) ^ 3 + (-3 : ℝ) * (X 18)) - (216506350946109661690930792689264116415736657828489416443445477560674150101823863688579 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) = (X 18 - (98480775301220805936674302459 / 50000000000000000000000000000 : ℝ)) * ((X 18) ^ 2 + (98480775301220805936674302459 / 50000000000000000000000000000 : ℝ) * (X 18) + (2198463103929541920270546386633052146385667877054213446681 / 2500000000000000000000000000000000000000000000000000000000 : ℝ)) := by ring
  have hs : Real.sqrt 3 < (216506350946109661690930792689264116415736657828489416443445477560674150101823863688579 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 := H18_C3
  have e2 := H18_sqrt3
  nlinarith [mul_pos (sub_pos.mpr hlt) hq]

lemma H18_loq : (((1969615506024416118733486049179 / 1000000000000000000000000000000 : ℚ) : ℚ) : ℝ) ≤ X 18 := by push_cast; exact H18_lo

lemma H18_hiq : X 18 ≤ (((98480775301220805936674302459 / 50000000000000000000000000000 : ℚ) : ℚ) : ℝ) := by push_cast; exact H18_hi

lemma H18_S0 : S 18 0 = S 18 1 * 0 := by simp [S]

lemma H18_S1 : S 18 1 = S 18 1 * 1 := by ring

lemma H18_S2 : S 18 2 = S 18 1 * ((X 18)) := by
  have e := S_rec 18 1
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at e
  linear_combination e - H18_S0 + X 18 * H18_S1 + S 18 1 * 0 * H18_min

lemma H18_S3 : S 18 3 = S 18 1 * ((X 18) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 18 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at e
  linear_combination e - H18_S1 + X 18 * H18_S2 + S 18 1 * 0 * H18_min

lemma H18_S4 : S 18 4 = S 18 1 * ((X 18) ^ 3 + (-2 : ℝ) * (X 18)) := by
  have e := S_rec 18 3
  rw [show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num] at e
  linear_combination e - H18_S2 + X 18 * H18_S3 + S 18 1 * 0 * H18_min

lemma H18_S5 : S 18 5 = S 18 1 * ((X 18) ^ 4 + (-3 : ℝ) * (X 18) ^ 2 + (1 : ℝ)) := by
  have e := S_rec 18 4
  rw [show (4 : ℤ) + 1 = 5 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num] at e
  linear_combination e - H18_S3 + X 18 * H18_S4 + S 18 1 * 0 * H18_min

lemma H18_S6 : S 18 6 = S 18 1 * ((X 18) ^ 5 + (-4 : ℝ) * (X 18) ^ 3 + (3 : ℝ) * (X 18)) := by
  have e := S_rec 18 5
  rw [show (5 : ℤ) + 1 = 6 by norm_num, show (5 : ℤ) - 1 = 4 by norm_num] at e
  linear_combination e - H18_S4 + X 18 * H18_S5 + S 18 1 * 0 * H18_min

lemma H18_S7 : S 18 7 = S 18 1 * ((X 18) ^ 4 + (-3 : ℝ) * (X 18) ^ 2 + (2 : ℝ)) := by
  have e := S_rec 18 6
  rw [show (6 : ℤ) + 1 = 7 by norm_num, show (6 : ℤ) - 1 = 5 by norm_num] at e
  linear_combination e - H18_S5 + X 18 * H18_S6 + S 18 1 * (1 : ℝ) * H18_min

lemma H18_S8 : S 18 8 = S 18 1 * ((X 18) ^ 3 + (-1 : ℝ) * (X 18)) := by
  have e := S_rec 18 7
  rw [show (7 : ℤ) + 1 = 8 by norm_num, show (7 : ℤ) - 1 = 6 by norm_num] at e
  linear_combination e - H18_S6 + X 18 * H18_S7 + S 18 1 * 0 * H18_min

lemma H18_S9 : S 18 9 = S 18 1 * ((2 : ℝ) * (X 18) ^ 2 + (-2 : ℝ)) := by
  have e := S_rec 18 8
  rw [show (8 : ℤ) + 1 = 9 by norm_num, show (8 : ℤ) - 1 = 7 by norm_num] at e
  linear_combination e - H18_S7 + X 18 * H18_S8 + S 18 1 * 0 * H18_min

lemma H18_S10 : S 18 10 = S 18 1 * ((X 18) ^ 3 + (-1 : ℝ) * (X 18)) := by
  have e := S_rec 18 9
  rw [show (9 : ℤ) + 1 = 10 by norm_num, show (9 : ℤ) - 1 = 8 by norm_num] at e
  linear_combination e - H18_S8 + X 18 * H18_S9 + S 18 1 * 0 * H18_min

lemma H18_S11 : S 18 11 = S 18 1 * ((X 18) ^ 4 + (-3 : ℝ) * (X 18) ^ 2 + (2 : ℝ)) := by
  have e := S_rec 18 10
  rw [show (10 : ℤ) + 1 = 11 by norm_num, show (10 : ℤ) - 1 = 9 by norm_num] at e
  linear_combination e - H18_S9 + X 18 * H18_S10 + S 18 1 * 0 * H18_min

lemma H18_S12 : S 18 12 = S 18 1 * ((X 18) ^ 5 + (-4 : ℝ) * (X 18) ^ 3 + (3 : ℝ) * (X 18)) := by
  have e := S_rec 18 11
  rw [show (11 : ℤ) + 1 = 12 by norm_num, show (11 : ℤ) - 1 = 10 by norm_num] at e
  linear_combination e - H18_S10 + X 18 * H18_S11 + S 18 1 * 0 * H18_min

lemma H18_S13 : S 18 13 = S 18 1 * ((X 18) ^ 4 + (-3 : ℝ) * (X 18) ^ 2 + (1 : ℝ)) := by
  have e := S_rec 18 12
  rw [show (12 : ℤ) + 1 = 13 by norm_num, show (12 : ℤ) - 1 = 11 by norm_num] at e
  linear_combination e - H18_S11 + X 18 * H18_S12 + S 18 1 * (1 : ℝ) * H18_min

lemma H18_S14 : S 18 14 = S 18 1 * ((X 18) ^ 3 + (-2 : ℝ) * (X 18)) := by
  have e := S_rec 18 13
  rw [show (13 : ℤ) + 1 = 14 by norm_num, show (13 : ℤ) - 1 = 12 by norm_num] at e
  linear_combination e - H18_S12 + X 18 * H18_S13 + S 18 1 * 0 * H18_min

lemma H18_S15 : S 18 15 = S 18 1 * ((X 18) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 18 14
  rw [show (14 : ℤ) + 1 = 15 by norm_num, show (14 : ℤ) - 1 = 13 by norm_num] at e
  linear_combination e - H18_S13 + X 18 * H18_S14 + S 18 1 * 0 * H18_min

lemma H18_S16 : S 18 16 = S 18 1 * ((X 18)) := by
  have e := S_rec 18 15
  rw [show (15 : ℤ) + 1 = 16 by norm_num, show (15 : ℤ) - 1 = 14 by norm_num] at e
  linear_combination e - H18_S14 + X 18 * H18_S15 + S 18 1 * 0 * H18_min

lemma H18_S17 : S 18 17 = S 18 1 * (1 : ℝ) := by
  have e := S_rec 18 16
  rw [show (16 : ℤ) + 1 = 17 by norm_num, show (16 : ℤ) - 1 = 15 by norm_num] at e
  linear_combination e - H18_S15 + X 18 * H18_S16 + S 18 1 * 0 * H18_min

lemma H18_S18 : S 18 18 = S 18 1 * 0 := by
  have e := S_rec 18 17
  rw [show (17 : ℤ) + 1 = 18 by norm_num, show (17 : ℤ) - 1 = 16 by norm_num] at e
  linear_combination e - H18_S16 + X 18 * H18_S17 + S 18 1 * 0 * H18_min

end LS44

/-! ## Facts for h = 30: X = 2cos(π/30) -/

namespace LS44

lemma H30_C0 : Cc 30 0 = 2 := by simp [Cc]

lemma H30_C1 : Cc 30 1 = X 30 := by simp [Cc, X]

lemma H30_C2 : Cc 30 2 = ((X 30) ^ 2 + (-2 : ℝ)) := by
  have e := C_rec 30 1
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at e
  linear_combination e - H30_C0 + X 30 * H30_C1

lemma H30_C3 : Cc 30 3 = ((X 30) ^ 3 + (-3 : ℝ) * (X 30)) := by
  have e := C_rec 30 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at e
  linear_combination e - H30_C1 + X 30 * H30_C2

lemma H30_C4 : Cc 30 4 = ((X 30) ^ 4 + (-4 : ℝ) * (X 30) ^ 2 + (2 : ℝ)) := by
  have e := C_rec 30 3
  rw [show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num] at e
  linear_combination e - H30_C2 + X 30 * H30_C3

lemma H30_C5 : Cc 30 5 = ((X 30) ^ 5 + (-5 : ℝ) * (X 30) ^ 3 + (5 : ℝ) * (X 30)) := by
  have e := C_rec 30 4
  rw [show (4 : ℤ) + 1 = 5 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num] at e
  linear_combination e - H30_C3 + X 30 * H30_C4

lemma H30_C6 : Cc 30 6 = ((X 30) ^ 6 + (-6 : ℝ) * (X 30) ^ 4 + (9 : ℝ) * (X 30) ^ 2 + (-2 : ℝ)) := by
  have e := C_rec 30 5
  rw [show (5 : ℤ) + 1 = 6 by norm_num, show (5 : ℤ) - 1 = 4 by norm_num] at e
  linear_combination e - H30_C4 + X 30 * H30_C5

lemma H30_sqrt3 : Cc 30 5 = Real.sqrt 3 := by
  unfold Cc
  rw [show Real.pi * ((5 : ℤ) : ℝ) / ((30 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
  ring

lemma H30_ge : (19 / 10 : ℝ) ≤ X 30 := by
  unfold X
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / ((30 : ℕ) : ℝ))
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  push_cast at h1 ⊢
  have h4 : (Real.pi / 30) ^ 2 ≤ (3.15 / 30) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); exact div_le_div_of_nonneg_right h2.le (by norm_num)
  nlinarith

lemma H30_le : X 30 ≤ 2 := by
  unfold X; nlinarith [Real.cos_le_one (Real.pi / ((30 : ℕ) : ℝ))]

lemma H30_min : ((X 30) ^ 8 + (-7 : ℝ) * (X 30) ^ 6 + (14 : ℝ) * (X 30) ^ 4 + (-8 : ℝ) * (X 30) ^ 2 + (1 : ℝ)) = 0 := by
  have e1 := H30_C5
  have e2 := H30_sqrt3
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm : (((X 30) ^ 2 + (-3 : ℝ))) * ((X 30) ^ 8 + (-7 : ℝ) * (X 30) ^ 6 + (14 : ℝ) * (X 30) ^ 4 + (-8 : ℝ) * (X 30) ^ 2 + (1 : ℝ)) = 0 := by
    linear_combination (((X 30) ^ 5 + (-5 : ℝ) * (X 30) ^ 3 + (5 : ℝ) * (X 30)) + Real.sqrt 3) * e2 - (((X 30) ^ 5 + (-5 : ℝ) * (X 30) ^ 3 + (5 : ℝ) * (X 30)) + Real.sqrt 3) * e1 + e3
  have hg := H30_ge
  exact (mul_eq_zero.mp hm).resolve_left (by nlinarith)

lemma H30_lo : (1989043790736546673845383889961 / 1000000000000000000000000000000 : ℝ) ≤ X 30 := by
  by_contra hlt; push_neg at hlt
  have hg := H30_ge
  have hl := H30_le
  have hq : 0 < ((X 30) ^ 4 + (1989043790736546673845383889961 / 1000000000000000000000000000000 : ℝ) * (X 30) ^ 3 + (-1043704798532388724142866504261360902788180779088407843418479 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) ^ 2 + (-2075974548882786203457889113164484124501740600325669521525723833972645480361543769009989319 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) + (870795713817590515147121648229804334390871643327496115136982180585762820036793971378698436614505549208188300636718673441 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by nlinarith
  have hid : (1732050807568877293527446341502505747048476987977212932390502799944986479662418946739368547213458523803039584939767093164596830975581377057360237225801 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - ((X 30) ^ 5 + (-5 : ℝ) * (X 30) ^ 3 + (5 : ℝ) * (X 30)) = ((1989043790736546673845383889961 / 1000000000000000000000000000000 : ℝ) - X 30) * ((X 30) ^ 4 + (1989043790736546673845383889961 / 1000000000000000000000000000000 : ℝ) * (X 30) ^ 3 + (-1043704798532388724142866504261360902788180779088407843418479 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) ^ 2 + (-2075974548882786203457889113164484124501740600325669521525723833972645480361543769009989319 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) + (870795713817590515147121648229804334390871643327496115136982180585762820036793971378698436614505549208188300636718673441 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by ring
  have hs : (1732050807568877293527446341502505747048476987977212932390502799944986479662418946739368547213458523803039584939767093164596830975581377057360237225801 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e1 := H30_C5
  have e2 := H30_sqrt3
  nlinarith [mul_pos (sub_pos.mpr hlt) hq]

lemma H30_hi : X 30 ≤ (994521895368273336922691944981 / 500000000000000000000000000000 : ℝ) := by
  by_contra hlt; push_neg at hlt
  have hg := H30_ge
  have hl := H30_le
  have hq : 0 < ((X 30) ^ 4 + (994521895368273336922691944981 / 500000000000000000000000000000 : ℝ) * (X 30) ^ 3 + (-260926199633097181035716626064345703801676921435179268909639 / 250000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) ^ 2 + (-259496818610348275432236139144701904862167220812262265129812743693704726632348432048571859 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) + (54424732113599407196695103015086929631419122828257399848997061366185291456446652255848123816835837571765893155947110321 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by nlinarith
  have hid : ((X 30) ^ 5 + (-5 : ℝ) * (X 30) ^ 3 + (5 : ℝ) * (X 30)) - (54126587736527415422732698172700708676007532915984996112158970918007686917491323700808927901190447974166658021024383922052056979334176425250069248901 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) = (X 30 - (994521895368273336922691944981 / 500000000000000000000000000000 : ℝ)) * ((X 30) ^ 4 + (994521895368273336922691944981 / 500000000000000000000000000000 : ℝ) * (X 30) ^ 3 + (-260926199633097181035716626064345703801676921435179268909639 / 250000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) ^ 2 + (-259496818610348275432236139144701904862167220812262265129812743693704726632348432048571859 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (X 30) + (54424732113599407196695103015086929631419122828257399848997061366185291456446652255848123816835837571765893155947110321 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by ring
  have hs : Real.sqrt 3 < (54126587736527415422732698172700708676007532915984996112158970918007686917491323700808927901190447974166658021024383922052056979334176425250069248901 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 := H30_C5
  have e2 := H30_sqrt3
  nlinarith [mul_pos (sub_pos.mpr hlt) hq]

lemma H30_loq : (((1989043790736546673845383889961 / 1000000000000000000000000000000 : ℚ) : ℚ) : ℝ) ≤ X 30 := by push_cast; exact H30_lo

lemma H30_hiq : X 30 ≤ (((994521895368273336922691944981 / 500000000000000000000000000000 : ℚ) : ℚ) : ℝ) := by push_cast; exact H30_hi

lemma H30_S0 : S 30 0 = S 30 1 * 0 := by simp [S]

lemma H30_S1 : S 30 1 = S 30 1 * 1 := by ring

lemma H30_S2 : S 30 2 = S 30 1 * ((X 30)) := by
  have e := S_rec 30 1
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at e
  linear_combination e - H30_S0 + X 30 * H30_S1 + S 30 1 * 0 * H30_min

lemma H30_S3 : S 30 3 = S 30 1 * ((X 30) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 30 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at e
  linear_combination e - H30_S1 + X 30 * H30_S2 + S 30 1 * 0 * H30_min

lemma H30_S4 : S 30 4 = S 30 1 * ((X 30) ^ 3 + (-2 : ℝ) * (X 30)) := by
  have e := S_rec 30 3
  rw [show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num] at e
  linear_combination e - H30_S2 + X 30 * H30_S3 + S 30 1 * 0 * H30_min

lemma H30_S5 : S 30 5 = S 30 1 * ((X 30) ^ 4 + (-3 : ℝ) * (X 30) ^ 2 + (1 : ℝ)) := by
  have e := S_rec 30 4
  rw [show (4 : ℤ) + 1 = 5 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num] at e
  linear_combination e - H30_S3 + X 30 * H30_S4 + S 30 1 * 0 * H30_min

lemma H30_S6 : S 30 6 = S 30 1 * ((X 30) ^ 5 + (-4 : ℝ) * (X 30) ^ 3 + (3 : ℝ) * (X 30)) := by
  have e := S_rec 30 5
  rw [show (5 : ℤ) + 1 = 6 by norm_num, show (5 : ℤ) - 1 = 4 by norm_num] at e
  linear_combination e - H30_S4 + X 30 * H30_S5 + S 30 1 * 0 * H30_min

lemma H30_S7 : S 30 7 = S 30 1 * ((X 30) ^ 6 + (-5 : ℝ) * (X 30) ^ 4 + (6 : ℝ) * (X 30) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 30 6
  rw [show (6 : ℤ) + 1 = 7 by norm_num, show (6 : ℤ) - 1 = 5 by norm_num] at e
  linear_combination e - H30_S5 + X 30 * H30_S6 + S 30 1 * 0 * H30_min

lemma H30_S8 : S 30 8 = S 30 1 * ((X 30) ^ 7 + (-6 : ℝ) * (X 30) ^ 5 + (10 : ℝ) * (X 30) ^ 3 + (-4 : ℝ) * (X 30)) := by
  have e := S_rec 30 7
  rw [show (7 : ℤ) + 1 = 8 by norm_num, show (7 : ℤ) - 1 = 6 by norm_num] at e
  linear_combination e - H30_S6 + X 30 * H30_S7 + S 30 1 * 0 * H30_min

lemma H30_S9 : S 30 9 = S 30 1 * ((X 30) ^ 4 + (-2 : ℝ) * (X 30) ^ 2) := by
  have e := S_rec 30 8
  rw [show (8 : ℤ) + 1 = 9 by norm_num, show (8 : ℤ) - 1 = 7 by norm_num] at e
  linear_combination e - H30_S7 + X 30 * H30_S8 + S 30 1 * (1 : ℝ) * H30_min

lemma H30_S10 : S 30 10 = S 30 1 * ((-1 : ℝ) * (X 30) ^ 7 + (7 : ℝ) * (X 30) ^ 5 + (-12 : ℝ) * (X 30) ^ 3 + (4 : ℝ) * (X 30)) := by
  have e := S_rec 30 9
  rw [show (9 : ℤ) + 1 = 10 by norm_num, show (9 : ℤ) - 1 = 8 by norm_num] at e
  linear_combination e - H30_S8 + X 30 * H30_S9 + S 30 1 * 0 * H30_min

lemma H30_S11 : S 30 11 = S 30 1 * ((X 30) ^ 4 + (-2 : ℝ) * (X 30) ^ 2 + (1 : ℝ)) := by
  have e := S_rec 30 10
  rw [show (10 : ℤ) + 1 = 11 by norm_num, show (10 : ℤ) - 1 = 9 by norm_num] at e
  linear_combination e - H30_S9 + X 30 * H30_S10 + S 30 1 * (-1 : ℝ) * H30_min

lemma H30_S12 : S 30 12 = S 30 1 * ((X 30) ^ 7 + (-6 : ℝ) * (X 30) ^ 5 + (10 : ℝ) * (X 30) ^ 3 + (-3 : ℝ) * (X 30)) := by
  have e := S_rec 30 11
  rw [show (11 : ℤ) + 1 = 12 by norm_num, show (11 : ℤ) - 1 = 10 by norm_num] at e
  linear_combination e - H30_S10 + X 30 * H30_S11 + S 30 1 * 0 * H30_min

lemma H30_S13 : S 30 13 = S 30 1 * ((X 30) ^ 6 + (-5 : ℝ) * (X 30) ^ 4 + (7 : ℝ) * (X 30) ^ 2 + (-2 : ℝ)) := by
  have e := S_rec 30 12
  rw [show (12 : ℤ) + 1 = 13 by norm_num, show (12 : ℤ) - 1 = 11 by norm_num] at e
  linear_combination e - H30_S11 + X 30 * H30_S12 + S 30 1 * (1 : ℝ) * H30_min

lemma H30_S14 : S 30 14 = S 30 1 * ((X 30) ^ 5 + (-3 : ℝ) * (X 30) ^ 3 + (X 30)) := by
  have e := S_rec 30 13
  rw [show (13 : ℤ) + 1 = 14 by norm_num, show (13 : ℤ) - 1 = 12 by norm_num] at e
  linear_combination e - H30_S12 + X 30 * H30_S13 + S 30 1 * 0 * H30_min

lemma H30_S15 : S 30 15 = S 30 1 * ((2 : ℝ) * (X 30) ^ 4 + (-6 : ℝ) * (X 30) ^ 2 + (2 : ℝ)) := by
  have e := S_rec 30 14
  rw [show (14 : ℤ) + 1 = 15 by norm_num, show (14 : ℤ) - 1 = 13 by norm_num] at e
  linear_combination e - H30_S13 + X 30 * H30_S14 + S 30 1 * 0 * H30_min

lemma H30_S16 : S 30 16 = S 30 1 * ((X 30) ^ 5 + (-3 : ℝ) * (X 30) ^ 3 + (X 30)) := by
  have e := S_rec 30 15
  rw [show (15 : ℤ) + 1 = 16 by norm_num, show (15 : ℤ) - 1 = 14 by norm_num] at e
  linear_combination e - H30_S14 + X 30 * H30_S15 + S 30 1 * 0 * H30_min

lemma H30_S17 : S 30 17 = S 30 1 * ((X 30) ^ 6 + (-5 : ℝ) * (X 30) ^ 4 + (7 : ℝ) * (X 30) ^ 2 + (-2 : ℝ)) := by
  have e := S_rec 30 16
  rw [show (16 : ℤ) + 1 = 17 by norm_num, show (16 : ℤ) - 1 = 15 by norm_num] at e
  linear_combination e - H30_S15 + X 30 * H30_S16 + S 30 1 * 0 * H30_min

lemma H30_S18 : S 30 18 = S 30 1 * ((X 30) ^ 7 + (-6 : ℝ) * (X 30) ^ 5 + (10 : ℝ) * (X 30) ^ 3 + (-3 : ℝ) * (X 30)) := by
  have e := S_rec 30 17
  rw [show (17 : ℤ) + 1 = 18 by norm_num, show (17 : ℤ) - 1 = 16 by norm_num] at e
  linear_combination e - H30_S16 + X 30 * H30_S17 + S 30 1 * 0 * H30_min

lemma H30_S19 : S 30 19 = S 30 1 * ((X 30) ^ 4 + (-2 : ℝ) * (X 30) ^ 2 + (1 : ℝ)) := by
  have e := S_rec 30 18
  rw [show (18 : ℤ) + 1 = 19 by norm_num, show (18 : ℤ) - 1 = 17 by norm_num] at e
  linear_combination e - H30_S17 + X 30 * H30_S18 + S 30 1 * (1 : ℝ) * H30_min

lemma H30_S20 : S 30 20 = S 30 1 * ((-1 : ℝ) * (X 30) ^ 7 + (7 : ℝ) * (X 30) ^ 5 + (-12 : ℝ) * (X 30) ^ 3 + (4 : ℝ) * (X 30)) := by
  have e := S_rec 30 19
  rw [show (19 : ℤ) + 1 = 20 by norm_num, show (19 : ℤ) - 1 = 18 by norm_num] at e
  linear_combination e - H30_S18 + X 30 * H30_S19 + S 30 1 * 0 * H30_min

lemma H30_S21 : S 30 21 = S 30 1 * ((X 30) ^ 4 + (-2 : ℝ) * (X 30) ^ 2) := by
  have e := S_rec 30 20
  rw [show (20 : ℤ) + 1 = 21 by norm_num, show (20 : ℤ) - 1 = 19 by norm_num] at e
  linear_combination e - H30_S19 + X 30 * H30_S20 + S 30 1 * (-1 : ℝ) * H30_min

lemma H30_S22 : S 30 22 = S 30 1 * ((X 30) ^ 7 + (-6 : ℝ) * (X 30) ^ 5 + (10 : ℝ) * (X 30) ^ 3 + (-4 : ℝ) * (X 30)) := by
  have e := S_rec 30 21
  rw [show (21 : ℤ) + 1 = 22 by norm_num, show (21 : ℤ) - 1 = 20 by norm_num] at e
  linear_combination e - H30_S20 + X 30 * H30_S21 + S 30 1 * 0 * H30_min

lemma H30_S23 : S 30 23 = S 30 1 * ((X 30) ^ 6 + (-5 : ℝ) * (X 30) ^ 4 + (6 : ℝ) * (X 30) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 30 22
  rw [show (22 : ℤ) + 1 = 23 by norm_num, show (22 : ℤ) - 1 = 21 by norm_num] at e
  linear_combination e - H30_S21 + X 30 * H30_S22 + S 30 1 * (1 : ℝ) * H30_min

lemma H30_S24 : S 30 24 = S 30 1 * ((X 30) ^ 5 + (-4 : ℝ) * (X 30) ^ 3 + (3 : ℝ) * (X 30)) := by
  have e := S_rec 30 23
  rw [show (23 : ℤ) + 1 = 24 by norm_num, show (23 : ℤ) - 1 = 22 by norm_num] at e
  linear_combination e - H30_S22 + X 30 * H30_S23 + S 30 1 * 0 * H30_min

lemma H30_S25 : S 30 25 = S 30 1 * ((X 30) ^ 4 + (-3 : ℝ) * (X 30) ^ 2 + (1 : ℝ)) := by
  have e := S_rec 30 24
  rw [show (24 : ℤ) + 1 = 25 by norm_num, show (24 : ℤ) - 1 = 23 by norm_num] at e
  linear_combination e - H30_S23 + X 30 * H30_S24 + S 30 1 * 0 * H30_min

lemma H30_S26 : S 30 26 = S 30 1 * ((X 30) ^ 3 + (-2 : ℝ) * (X 30)) := by
  have e := S_rec 30 25
  rw [show (25 : ℤ) + 1 = 26 by norm_num, show (25 : ℤ) - 1 = 24 by norm_num] at e
  linear_combination e - H30_S24 + X 30 * H30_S25 + S 30 1 * 0 * H30_min

lemma H30_S27 : S 30 27 = S 30 1 * ((X 30) ^ 2 + (-1 : ℝ)) := by
  have e := S_rec 30 26
  rw [show (26 : ℤ) + 1 = 27 by norm_num, show (26 : ℤ) - 1 = 25 by norm_num] at e
  linear_combination e - H30_S25 + X 30 * H30_S26 + S 30 1 * 0 * H30_min

lemma H30_S28 : S 30 28 = S 30 1 * ((X 30)) := by
  have e := S_rec 30 27
  rw [show (27 : ℤ) + 1 = 28 by norm_num, show (27 : ℤ) - 1 = 26 by norm_num] at e
  linear_combination e - H30_S26 + X 30 * H30_S27 + S 30 1 * 0 * H30_min

lemma H30_S29 : S 30 29 = S 30 1 * (1 : ℝ) := by
  have e := S_rec 30 28
  rw [show (28 : ℤ) + 1 = 29 by norm_num, show (28 : ℤ) - 1 = 27 by norm_num] at e
  linear_combination e - H30_S27 + X 30 * H30_S28 + S 30 1 * 0 * H30_min

lemma H30_S30 : S 30 30 = S 30 1 * 0 := by
  have e := S_rec 30 29
  rw [show (29 : ℤ) + 1 = 30 by norm_num, show (29 : ℤ) - 1 = 28 by norm_num] at e
  linear_combination e - H30_S28 + X 30 * H30_S29 + S 30 1 * 0 * H30_min

lemma H30_phi : φ = ((X 30) ^ 6 + (-6 : ℝ) * (X 30) ^ 4 + (9 : ℝ) * (X 30) ^ 2 + (-2 : ℝ)) := by
  rw [← H30_C6]; unfold Cc φ
  rw [show Real.pi * ((6 : ℤ) : ℝ) / ((30 : ℕ) : ℝ) = Real.pi / 5 by push_cast; ring, Real.cos_pi_div_five]
  ring

lemma phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ; have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num); linear_combination this / 4

lemma phi_lo : (1.618 : ℝ) < φ := by
  unfold φ; have := (Real.lt_sqrt (x := 2.236) (y := 5) (by norm_num)).mpr (by norm_num); linarith

lemma phi_hi : φ < (1.6181 : ℝ) := by
  unfold φ; have := (Real.sqrt_lt' (x := 5) (y := 2.2362) (by norm_num)).mpr (by norm_num); linarith

end LS44
