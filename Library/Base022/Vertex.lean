/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue
public import Library.Base022.Defs
public import Library.Base022.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

namespace Vertex

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section VertexInternal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- under the hypotheses of `Defs.VertexS`, `T = S ∘ w'` fixes the vertex `⟨r, y⟩`.
`T ⟨r, y⟩ = ⟨S r, σ(u λ_r) x_{S r}⟩` with `u = chooseU χ r (σ(w') y)` (`Glue.tmap_S_apply`); here `S r = r`,
`σ(w') y = -y`, `λ_r = c_w` (`Model.lam_of_not_mem_lev`), `x_r = y`, so the point is
`σ(u) (σ(c_w) y) = σ(u) (-y) = -σ(u) y = y`, since `σ(u) x_r = -y` (`Model.chooseU_spec`, witness `w'`). -/
theorem tmap_fixes [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {r y : B →₀ ℝ} {w' : W}
    (hS : Sphi χ r = r) (h0 : r ∉ lev χ 0) (hxv : xv χ r = y)
    (hcw : CoxeterSystem.geometricRepresentation cs (χ.prod false) y = -y)
    (hw' : CoxeterSystem.geometricRepresentation cs w' y = -y) :
    Tmap χ Refl.S w' ⟨r, y⟩ = ⟨r, y⟩ := by
  have hT : Tmap χ Refl.S w' ⟨r, y⟩ = ⟨Sphi χ r, CoxeterSystem.geometricRepresentation cs
      (chooseU χ r (CoxeterSystem.geometricRepresentation cs w' y) * lam χ r) (xv χ (Sphi χ r))⟩ :=
    Glue.tmap_S_apply χ w' ⟨r, y⟩
  have hu : CoxeterSystem.geometricRepresentation cs (chooseU χ r (-y)) (xv χ r) = -y :=
    Model.chooseU_spec (a := r) (y := -y) χ ⟨w', by rw [hxv, hw']⟩
  rw [hxv] at hu
  rw [hT, hw', Model.lam_of_not_mem_lev χ h0, hS, hxv, Glue.geometricRepresentation_mul_apply, hcw,
    map_neg (CoxeterSystem.geometricRepresentation cs (chooseU χ r (-y))) y, hu, neg_neg]

/-- `{⟨r, y⟩}` is a face of `CPF(W)` when `r ∈ Φ_{≥-1}` and `y = x_r` (`Model.singleton_mem_cpf` with
`u = 1`). -/
theorem singleton_face [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {r y : B →₀ ℝ}
    (hr : r ∈ aPos cs) (hxv : xv χ r = y) :
    ({⟨r, y⟩} : Finset (CPFVtx B)) ∈ cpf cs χ := by
  refine (Model.singleton_mem_cpf cs χ ⟨r, y⟩).2 ⟨hr, 1, ?_⟩
  show y = CoxeterSystem.geometricRepresentation cs 1 (xv χ r)
  rw [Glue.geometricRepresentation_one_apply, hxv]

end VertexInternal

section VERTEX

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- with `Sphi χ r = r`,
`λ_r = c_w` (`Model.lam_of_not_mem_lev`), `σ(w') y = -y` and `c_w y = -y`, `T = S ∘ w'` maps `⟨r, y⟩` to
`⟨r, σ(u c_w) y⟩ = ⟨r, σ(u) (-y)⟩ = ⟨r, y⟩` (`u = chooseU χ r (-y)` maps `y = x_r` to `-y`, `Model.chooseU_spec`
with the witness `w'`; `Glue.tmap_S_apply`); `{⟨r, y⟩}` is a face (`Model.singleton_mem_cpf` with `u = 1`), hence
an atom (`Model.singleton_mem_atoms_iff`) and a vertex of `K(S, w')` (`Model.singleton_mem_orbitC`,
`Glue.kfw_eq`). -/
theorem vertexS [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Defs.VertexS cs χ := by
  intro r y w' hr hS h0 hxv hcw hw'
  have hfix : Tmap χ Refl.S w' ⟨r, y⟩ = ⟨r, y⟩ := tmap_fixes cs χ hS h0 hxv hcw hw'
  have hatom : ({⟨r, y⟩} : Finset (CPFVtx B)) ∈ atoms (cpf cs χ) (Tmap χ Refl.S w') :=
    Model.singleton_mem_atoms_iff.2 ⟨singleton_face cs χ hr hxv, hfix⟩
  refine ⟨hfix, hatom, ?_⟩
  rw [Glue.kfw_eq]
  exact Model.singleton_mem_orbitC hatom

end VERTEX

end Vertex

end F22
