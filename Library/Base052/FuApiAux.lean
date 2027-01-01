/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared
public import Library.Base052.InvApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace FuApiAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Shared

/-! ### `S^s` as a vertex map -/

/-- `s = true` is `S`, `s = false` is the identity. -/
noncomputable def sF (Q : CoxFactor) (s : Bool) : CPFVtx Q.B → CPFVtx Q.B :=
  if s then Sx Q.chi else id

theorem sF_true (Q : CoxFactor) (v : CPFVtx Q.B) : sF Q true v = Sx Q.chi v := rfl

theorem sF_false (Q : CoxFactor) (v : CPFVtx Q.B) : sF Q false v = v := rfl

theorem sF_root (Q : CoxFactor) (s : Bool) (v : CPFVtx Q.B) :
    (sF Q s v).root = (if s then Sphi Q.chi else id) v.root := by
  cases s
  · rfl
  · exact sx_root Q v

theorem sF_mem_verts (Q : CoxFactor) (s : Bool) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    sF Q s v ∈ verts (cpf Q.cs Q.chi) := by
  cases s
  · exact hv
  · exact sx_mem_verts Q hv

theorem sF_sF (Q : CoxFactor) (s : Bool) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    sF Q s (sF Q s v) = v := by
  cases s
  · rfl
  · exact sx_sx Q hv

theorem sF_act (Q : CoxFactor) (s : Bool) (q : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    sF Q s (act Q.cs q v) = act Q.cs q (sF Q s v) := by
  cases s
  · rfl
  · exact sx_act Q q hv

theorem dact_sF (Q : CoxFactor) (s : Bool) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (sF Q s v) = sF Q s (dact D v) := by
  cases s
  · rfl
  · exact dact_sx Q hD hv

theorem sF_isSimpAut (Q : CoxFactor) (s : Bool) : IsSimpAut (cpf Q.cs Q.chi) (sF Q s) := by
  cases s
  · exact fxo_isSimpAut Q none
  · exact fx_isSimpAut Q F16.Refl.S

/-! ### small facts on diagram automorphisms and on `R^k` -/

theorem isColDiag_inv (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) : IsColDiag Q D⁻¹ := by
  refine ⟨fun i i' => ?_, fun i => ?_⟩
  · have e : ∀ x, D (D⁻¹ x) = x := fun x => D.apply_symm_apply x
    have := hD.1 (D⁻¹ i) (D⁻¹ i')
    rw [e, e] at this
    exact this.symm
  · have e : ∀ x, D (D⁻¹ x) = x := fun x => D.apply_symm_apply x
    have := hD.2 (D⁻¹ i)
    rw [e] at this
    exact this.symm

theorem rx_cancel (Q : CoxFactor) {w : CPFVtx Q.B} (hw : w ∈ verts (cpf Q.cs Q.chi)) (m t : ℕ)
    (h : Q.chi.order + 2 ∣ m + t) : (Rx Q.chi)^[t] ((Rx Q.chi)^[m] w) = w := by
  rw [← Function.iterate_add_apply, add_comm, rx_iter_mod Q _ hw, Nat.mod_eq_zero_of_dvd h]
  rfl

theorem mapDomain_inv_mapDomain {B : Type} (D : Equiv.Perm B) (a : B →₀ ℝ) :
    Finsupp.mapDomain (⇑D⁻¹) (Finsupp.mapDomain (⇑D) a) = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (⇑D⁻¹ ∘ ⇑D : B → B) = id := by
    funext x
    simp
  rw [this, Finsupp.mapDomain_id]

theorem step2 (Q : CoxFactor)
    (hJV72 : ∀ (Q' : CoxFactor), 2 ≤ Fintype.card Q'.B → ∀ L' : CPFVtx Q'.B → CPFVtx Q'.B,
      IsSimpAut (cpf Q'.cs Q'.chi) L' → (∀ v ∈ verts (cpf Q'.cs Q'.chi), (L' v).root = v.root) →
        ∃ q : Q'.G, ∀ v ∈ verts (cpf Q'.cs Q'.chi), L' v = act Q'.cs q v)
    (hrank : 2 ≤ Fintype.card Q.B)
    (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) (hb : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root)
    (m : ℕ) (s : Bool) (D : Equiv.Perm Q.B) (hD : IsColDiag Q D)
    (hbD : ∀ a ∈ aPos Q.cs,
      b a = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[m] (Finsupp.mapDomain D a))) :
    ∃ u' : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi),
      L v = sF Q s ((Rx Q.chi)^[m] (dact D (act Q.cs u' v))) := by
  have hDi : IsColDiag Q D⁻¹ := isColDiag_inv Q hD
  set t : ℕ := (m + 1) * (Q.chi.order + 2) - m with ht
  have hle : m ≤ (m + 1) * (Q.chi.order + 2) := by nlinarith
  have hmt : m + t = (m + 1) * (Q.chi.order + 2) := by omega
  have hdvd1 : Q.chi.order + 2 ∣ m + t := by rw [hmt]; exact Dvd.intro_left _ rfl
  have hdvd2 : Q.chi.order + 2 ∣ t + m := by rw [Nat.add_comm t m]; exact hdvd1
  let L' : CPFVtx Q.B → CPFVtx Q.B := dact D⁻¹ ∘ (Rx Q.chi)^[t] ∘ sF Q s ∘ L
  have hL' : IsSimpAut (cpf Q.cs Q.chi) L' :=
    isSimpAut_comp _ (dact_isSimpAut Q hDi)
      (isSimpAut_comp _ (rx_iter_isSimpAut Q t) (isSimpAut_comp _ (sF_isSimpAut Q s) hL))
  have hLroot : ∀ v ∈ verts (cpf Q.cs Q.chi),
      (sF Q s (L v)).root = ((Rx Q.chi)^[m] (dact D v)).root := by
    intro v hv
    have hy : (Rx Q.chi)^[m] (dact D v) ∈ verts (cpf Q.cs Q.chi) :=
      rx_iter_mem_verts Q m (dact_mem_verts Q hD hv)
    have hyroot : ((Rx Q.chi)^[m] (dact D v)).root = (Rphi Q.chi)^[m] (Finsupp.mapDomain D v.root) := by
      rw [rx_iter_root, dact_root]
    have h1 : (sF Q s (L v)).root = (if s then Sphi Q.chi else id) (b v.root) := by
      rw [sF_root, hb v hv]
    have h2 := congrArg CPFVtx.root (sF_sF Q s hy)
    rw [sF_root, sF_root, hyroot] at h2
    rw [h1, hbD v.root (root_mem_aPos Q hv), hyroot]
    exact h2
  have hroot : ∀ v ∈ verts (cpf Q.cs Q.chi), (L' v).root = v.root := by
    intro v hv
    have e1 : (L' v).root =
        Finsupp.mapDomain (⇑D⁻¹) ((Rphi Q.chi)^[t] (sF Q s (L v)).root) := by
      show (dact D⁻¹ ((Rx Q.chi)^[t] (sF Q s (L v)))).root = _
      rw [dact_root, rx_iter_root]
    rw [e1, hLroot v hv, ← rx_iter_root Q t, rx_cancel Q (dact_mem_verts Q hD hv) m t hdvd1, dact_root,
      mapDomain_inv_mapDomain]
  obtain ⟨u', hu'⟩ := hJV72 Q hrank L' hL' hroot
  refine ⟨u', fun v hv => ?_⟩
  have hLv : L v ∈ verts (cpf Q.cs Q.chi) := hL.1.mapsTo hv
  have hw : sF Q s (L v) ∈ verts (cpf Q.cs Q.chi) := sF_mem_verts Q s hLv
  have h1 : L' v = act Q.cs u' v := hu' v hv
  have h2 : dact D (L' v) = dact D (act Q.cs u' v) := by rw [h1]
  have h3 : dact D (L' v) = (Rx Q.chi)^[t] (sF Q s (L v)) := by
    show dact D (dact D⁻¹ _) = _
    rw [← dact_mul, mul_inv_cancel, dact_one]
    rfl
  rw [h3] at h2
  rw [← h2, rx_cancel Q hw t m hdvd2, sF_sF Q s hLv]

theorem refl_form (Q : CoxFactor) (m k e : ℕ) (hm : m = k + (k + e))
    (D : Equiv.Perm Q.B) (hD : IsColDiag Q D) (u' : Q.G) (L : CPFVtx Q.B → CPFVtx Q.B)
    (hform : ∀ v ∈ verts (cpf Q.cs Q.chi),
      L v = Sx Q.chi ((Rx Q.chi)^[m] (dact D (act Q.cs u' v)))) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      (Rx Q.chi)^[k] (L v) =
        Sx Q.chi ((Rx Q.chi)^[e] (dact D (act Q.cs u' ((Rx Q.chi)^[k] v)))) := by
  intro v hv
  have hx : act Q.cs u' v ∈ verts (cpf Q.cs Q.chi) := act_mem_verts Q u' hv
  have hy : dact D (act Q.cs u' v) ∈ verts (cpf Q.cs Q.chi) := dact_mem_verts Q hD hx
  have h1 : (Rx Q.chi)^[m] (dact D (act Q.cs u' v)) =
      (Rx Q.chi)^[k] ((Rx Q.chi)^[k + e] (dact D (act Q.cs u' v))) := by
    rw [← Function.iterate_add_apply, ← hm]
  have h2 : dact D (act Q.cs u' ((Rx Q.chi)^[k] v)) = (Rx Q.chi)^[k] (dact D (act Q.cs u' v)) := by
    rw [← rx_iter_act Q k u' v hv, dact_rx_iter Q hD k hx]
  rw [hform v hv, h1, rx_iter_sx_rx_iter Q k (rx_iter_mem_verts Q _ hy), h2, ← Function.iterate_add_apply,
    add_comm]

theorem LL_form (Q : CoxFactor) (m : ℕ) (D : Equiv.Perm Q.B) (hD : IsColDiag Q D) (hDD : D * D = 1)
    (u' : Q.G) (L : CPFVtx Q.B → CPFVtx Q.B)
    (hform : ∀ v ∈ verts (cpf Q.cs Q.chi), L v = (Rx Q.chi)^[m] (dact D (act Q.cs u' v)))
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    L (L v) = (Rx Q.chi)^[m + m] (act Q.cs (phiD Q D hD.1 u' * u') v) := by
  have hx : act Q.cs u' v ∈ verts (cpf Q.cs Q.chi) := act_mem_verts Q u' hv
  have hw : dact D (act Q.cs u' v) ∈ verts (cpf Q.cs Q.chi) := dact_mem_verts Q hD hx
  have hLv : L v = (Rx Q.chi)^[m] (dact D (act Q.cs u' v)) := hform v hv
  have hLvm : L v ∈ verts (cpf Q.cs Q.chi) := by rw [hLv]; exact rx_iter_mem_verts Q m hw
  have hz : act Q.cs u' (dact D (act Q.cs u' v)) ∈ verts (cpf Q.cs Q.chi) := act_mem_verts Q u' hw
  rw [hform _ hLvm, hLv, ← rx_iter_act Q m u' _ hw, dact_rx_iter Q hD m hz, ← Function.iterate_add_apply,
    dact_act Q hD u', ← dact_mul, hDD, dact_one, ← act_mul]

theorem arith (h m : ℕ) (hdvd : h + 2 ∣ 2 * m) :
    h + 2 ∣ m ∨ (Even h ∧ m % (h + 2) = (h + 2) / 2) := by
  by_cases hm : h + 2 ∣ m
  · exact Or.inl hm
  · right
    obtain ⟨c, hc⟩ := hdvd
    rcases Nat.even_or_odd h with he | ho
    · refine ⟨he, ?_⟩
      obtain ⟨a, ha⟩ := he
      have h2 : 2 * m = 2 * ((a + 1) * c) := by rw [hc, ha]; ring
      have hm' : m = (a + 1) * c := Nat.eq_of_mul_eq_mul_left (by norm_num) h2
      rcases Nat.even_or_odd c with ⟨d, hd⟩ | ⟨d, hd⟩
      · exact absurd ⟨d, by rw [hm', hd, ha]; ring⟩ hm
      · have h3 : m = (a + 1) + (h + 2) * d := by rw [hm', hd, ha]; ring
        rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
    · exfalso
      apply hm
      obtain ⟨a, ha⟩ := ho
      have hcop : Nat.Coprime (h + 2) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact hcop.dvd_of_dvd_mul_left ⟨c, hc⟩

local notation "GR" => F16.CoxeterSystem.geometricRepresentation

theorem q2_eq {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (j : Fin pres.r) (n : W)
    (D : Equiv.Perm (pres.Q j).B) (hD : IsColDiag (pres.Q j) D) (hDD : D * D = 1)
    (u' q2 : (pres.Q j).G)
    (hind : ∀ q : (pres.Q j).G, n * pres.iota j q * n⁻¹ =
      pres.iota j (phiD (pres.Q j) D hD.1 (u' * q * u'⁻¹)))
    (hind0 : ∀ i, (n * (pres.iota j u')⁻¹) * pres.iota j ((pres.Q j).cs.simple i) *
        (n * (pres.iota j u')⁻¹)⁻¹ = pres.iota j ((pres.Q j).cs.simple (D i)))
    (hSQ : ∀ i,
      GR cs (pres.iota j q2) (GR cs pres.y (F16.simpleRoot (pres.e j i))) =
        GR cs (n * n) (GR cs pres.y (F16.simpleRoot (pres.e j i)))) :
    q2 = phiD (pres.Q j) D hD.1 u' * u' := by
  classical
  have he : Function.Injective (pres.e j) := by
    intro i i' h
    have := hP.2.2.2.1 (a₁ := ⟨j, i⟩) (a₂ := ⟨j, i'⟩) h
    simpa using this
  obtain ⟨ε, hε, hβ⟩ := InvApi.sign_step cs χ σ pres hP j (n * (pres.iota j u')⁻¹) D hD.1 hind0
  have hDD' : ∀ i, D (D i) = i := fun i => by
    have := congrArg (fun f : Equiv.Perm (pres.Q j).B => f i) hDD
    simpa using this
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hβ2 : ∀ i, GR cs ((n * (pres.iota j u')⁻¹) * (n * (pres.iota j u')⁻¹))
      (GR cs pres.y (F16.simpleRoot (pres.e j i))) = GR cs pres.y (F16.simpleRoot (pres.e j i)) := by
    intro i
    rw [map_mul, Module.End.mul_apply, hβ i, map_smul, hβ (D i), smul_smul, hεε, hDD', one_smul]
  have hfix : ∀ c : (pres.Q j).B →₀ ℝ,
      GR cs ((n * (pres.iota j u')⁻¹) * (n * (pres.iota j u')⁻¹))
        (GR cs pres.y (Finsupp.mapDomain (pres.e j) c)) =
        GR cs pres.y (Finsupp.mapDomain (pres.e j) c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hf']
    | single i r =>
      rw [Finsupp.mapDomain_single]
      have : (Finsupp.single (pres.e j i) r : B →₀ ℝ) = r • F16.simpleRoot (pres.e j i) := by
        simp [F16.simpleRoot]
      rw [this, map_smul, map_smul, hβ2 i]
  have hconj : ∀ q, (n * (pres.iota j u')⁻¹) * pres.iota j q * (n * (pres.iota j u')⁻¹)⁻¹ =
      pres.iota j (phiD (pres.Q j) D hD.1 q) := by
    intro q
    have h := hind (u'⁻¹ * q * u')
    have e : u' * (u'⁻¹ * q * u') * u'⁻¹ = q := by group
    rw [e] at h
    rw [← h, map_mul, map_mul, map_inv]
    group
  have hnn : n * n = pres.iota j (phiD (pres.Q j) D hD.1 u') *
      ((n * (pres.iota j u')⁻¹) * (n * (pres.iota j u')⁻¹)) * pres.iota j u' := by
    have hn : n = (n * (pres.iota j u')⁻¹) * pres.iota j u' := by group
    have hcomm : (n * (pres.iota j u')⁻¹) * pres.iota j u' =
        pres.iota j (phiD (pres.Q j) D hD.1 u') * (n * (pres.iota j u')⁻¹) :=
      mul_inv_eq_iff_eq_mul.mp (hconj u')
    calc n * n = ((n * (pres.iota j u')⁻¹) * pres.iota j u') * ((n * (pres.iota j u')⁻¹) * pres.iota j u') := by
          rw [← hn]
      _ = ((n * (pres.iota j u')⁻¹) * pres.iota j u') * (n * (pres.iota j u')⁻¹) * pres.iota j u' := by
          group
      _ = pres.iota j (phiD (pres.Q j) D hD.1 u') * (n * (pres.iota j u')⁻¹) *
            (n * (pres.iota j u')⁻¹) * pres.iota j u' := by rw [hcomm]
      _ = _ := by group
  have key : ∀ i, GR cs pres.y (Finsupp.mapDomain (pres.e j)
        (GR (pres.Q j).cs q2 (F16.simpleRoot i))) =
      GR cs pres.y (Finsupp.mapDomain (pres.e j)
        (GR (pres.Q j).cs (phiD (pres.Q j) D hD.1 u' * u') (F16.simpleRoot i))) := by
    intro i
    have h1 := hSQ i
    have hsr : F16.simpleRoot (pres.e j i) = Finsupp.mapDomain (pres.e j) (F16.simpleRoot i) := by
      simp [F16.simpleRoot, Finsupp.mapDomain_single]
    rw [hsr, Shared.iota_transport cs χ σ pres hP j q2 (F16.simpleRoot i), hnn] at h1
    rw [h1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Shared.iota_transport cs χ σ pres hP j u' (F16.simpleRoot i), hfix,
      Shared.iota_transport cs χ σ pres hP j _ _, map_mul, Module.End.mul_apply]
  have key2 : ∀ i, GR (pres.Q j).cs q2 (F16.simpleRoot i) =
      GR (pres.Q j).cs (phiD (pres.Q j) D hD.1 u' * u') (F16.simpleRoot i) := by
    intro i
    have h' := congrArg (GR cs pres.y⁻¹) (key i)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, Module.End.one_apply] at h'
    exact Finsupp.mapDomain_injective he h'
  apply F16.Glue.geometricRepresentation_injective (pres.Q j).cs
  apply Finsupp.lhom_ext
  intro a r
  have : (Finsupp.single a r : (pres.Q j).B →₀ ℝ) = r • F16.simpleRoot a := by simp [F16.simpleRoot]
  rw [this, map_smul, map_smul, key2]

theorem conj_phi {W : Type} [Group W] (Q : CoxFactor) (ι : Q.G →* W) (g : W) (D : Equiv.Perm Q.B)
    (hM : ∀ i i', Q.M (D i) (D i') = Q.M i i')
    (hind : ∀ i, g * ι (Q.cs.simple i) * g⁻¹ = ι (Q.cs.simple (D i))) (q : Q.G) :
    g * ι q * g⁻¹ = ι (phiD Q D hM q) := by
  refine Q.cs.simple_induction (p := fun w => g * ι w * g⁻¹ = ι (phiD Q D hM w)) q (fun i => ?_) ?_
    (fun x y hx hy => ?_)
  · rw [phiD_simple]; exact hind i
  · simp
  · simp only [map_mul]
    rw [← hx, ← hy]
    group

theorem phi_opp (Q : CoxFactor) (D δ : Equiv.Perm Q.B) (hM : ∀ i i', Q.M (D i) (D i') = Q.M i i')
    (hM' : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') (hδ : ∀ i, δ i = oppPerm Q (D i)) (x : Q.G) :
    phiD Q δ hM' x = F16.longest Q.cs Set.univ * phiD Q D hM x * F16.longest Q.cs Set.univ := by
  have h00 := longest_mul_self Q
  refine Q.cs.simple_induction (p := fun w => phiD Q δ hM' w =
    F16.longest Q.cs Set.univ * phiD Q D hM w * F16.longest Q.cs Set.univ) x (fun i => ?_) ?_
    (fun y z hy hz => ?_)
  · rw [phiD_simple, phiD_simple, longest_conj_simple, hδ]
  · rw [map_one, map_one, mul_one, h00]
  · rw [map_mul, map_mul, hy, hz]
    calc _ = F16.longest Q.cs Set.univ * phiD Q D hM y * (F16.longest Q.cs Set.univ * F16.longest Q.cs Set.univ) *
          phiD Q D hM z * F16.longest Q.cs Set.univ := by group
      _ = _ := by rw [h00]; group

theorem fub1_core {W : Type} [Group W] (Q : CoxFactor) (ι : Q.G →* W)
    (L : CPFVtx Q.B → CPFVtx Q.B) (n : W) (D : Equiv.Perm Q.B) (hD : IsColDiag Q D) (hDD : D * D = 1)
    (u' : Q.G)
    (hind : ∀ i, (n * (ι u')⁻¹) * ι (Q.cs.simple i) * (n * (ι u')⁻¹)⁻¹ = ι (Q.cs.simple (D i)))
    (hcases : (∃ e k : ℕ, e ≤ 1 ∧ (∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi),
            (Rx Q.chi)^[k] (act Q.cs q v) = act Q.cs q ((Rx Q.chi)^[k] v)) ∧
          ∀ v ∈ verts (cpf Q.cs Q.chi),
          (Rx Q.chi)^[k] (L v) = Sx Q.chi ((Rx Q.chi)^[e] (dact D (act Q.cs u' ((Rx Q.chi)^[k] v))))) ∨
        (∀ v ∈ verts (cpf Q.cs Q.chi), L v = dact D (act Q.cs u' v)) ∨
        (Even Q.chi.order ∧ ∃ δ'' : Equiv.Perm Q.B,
          (∀ i, δ'' i = F16.opp Q.cs Set.univ (D i)) ∧ IsColDiag Q δ'' ∧ δ'' * δ'' = 1 ∧
          ∀ v ∈ verts (cpf Q.cs Q.chi),
            L v = act Q.cs (F16.longest Q.cs Set.univ) (dact δ'' (act Q.cs u' v)))) :
    ∃ (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (k : ℕ),
      IsColDiag Q δ ∧ δ * δ = 1 ∧ (F = none → k = 0) ∧
      (∀ i, ((ι u)⁻¹ * n) * ι (Q.cs.simple i) * ((ι u)⁻¹ * n)⁻¹ = ι (Q.cs.simple (δ i))) ∧
      (∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi),
            (Rx Q.chi)^[k] (act Q.cs q v) = act Q.cs q ((Rx Q.chi)^[k] v)) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] (L v) = pieceT Q F u δ ((Rx Q.chi)^[k] v) := by
  have hconj := conj_phi Q ι (n * (ι u')⁻¹) D hD.1 hind
  have hu : (ι (phiD Q D hD.1 u'))⁻¹ * n = n * (ι u')⁻¹ := by
    rw [← hconj u']
    group
  have hind' : ∀ i, ((ι (phiD Q D hD.1 u'))⁻¹ * n) * ι (Q.cs.simple i) *
      ((ι (phiD Q D hD.1 u'))⁻¹ * n)⁻¹ = ι (Q.cs.simple (D i)) := by
    intro i
    rw [hu]
    exact hind i
  rcases hcases with ⟨e, k, he, heq, hk⟩ | hpure | ⟨hev, δ'', hδ1, hδc, hδδ, hL3⟩
  · rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · refine ⟨some F16.Refl.S, phiD Q D hD.1 u', D, k, hD, hDD, (fun h => by simp at h), hind', heq,
        fun v hv => ?_⟩
      rw [hk v hv]
      show Sx Q.chi (dact D (act Q.cs u' ((Rx Q.chi)^[k] v))) =
        Sx Q.chi (act Q.cs (phiD Q D hD.1 u') (dact D ((Rx Q.chi)^[k] v)))
      rw [dact_act Q hD u']
    · refine ⟨some F16.Refl.SR, phiD Q D hD.1 u', D, k, hD, hDD, (fun h => by simp at h), hind', heq,
        fun v hv => ?_⟩
      rw [hk v hv]
      show Sx Q.chi (Rx Q.chi (dact D (act Q.cs u' ((Rx Q.chi)^[k] v)))) =
        Sx Q.chi (Rx Q.chi (act Q.cs (phiD Q D hD.1 u') (dact D ((Rx Q.chi)^[k] v))))
      rw [dact_act Q hD u']
  · refine ⟨none, phiD Q D hD.1 u', D, 0, hD, hDD, fun _ => rfl, hind', fun q v hv => rfl, fun v hv => ?_⟩
    show L v = act Q.cs (phiD Q D hD.1 u') (dact D v)
    rw [hpure v hv, dact_act Q hD u']
  · have hδeq : δ'' = oppPerm Q * D := Equiv.ext hδ1
    have h00 := longest_mul_self Q
    have hw0 : (F16.longest Q.cs Set.univ)⁻¹ = F16.longest Q.cs Set.univ := inv_eq_of_mul_eq_one_right h00
    have hphi := phi_opp Q D δ'' hD.1 hδc.1 hδ1 u'
    have hu3 : F16.longest Q.cs Set.univ * phiD Q δ'' hδc.1 u' = phiD Q D hD.1 u' * F16.longest Q.cs Set.univ := by
      rw [hphi]
      calc _ = (F16.longest Q.cs Set.univ * F16.longest Q.cs Set.univ) * phiD Q D hD.1 u' *
            F16.longest Q.cs Set.univ := by group
        _ = _ := by rw [h00]; group
    refine ⟨none, F16.longest Q.cs Set.univ * phiD Q δ'' hδc.1 u', δ'', 0, hδc, hδδ, fun _ => rfl, ?_,
      fun q v hv => rfl, fun v hv => ?_⟩
    · intro i
      have hg : (ι (F16.longest Q.cs Set.univ * phiD Q δ'' hδc.1 u'))⁻¹ * n =
          (ι (F16.longest Q.cs Set.univ))⁻¹ * (n * (ι u')⁻¹) := by
        rw [hu3, map_mul, mul_inv_rev, mul_assoc, hu]
      rw [hg]
      calc ((ι (F16.longest Q.cs Set.univ))⁻¹ * (n * (ι u')⁻¹)) * ι (Q.cs.simple i) *
            ((ι (F16.longest Q.cs Set.univ))⁻¹ * (n * (ι u')⁻¹))⁻¹
          = (ι (F16.longest Q.cs Set.univ))⁻¹ * ((n * (ι u')⁻¹) * ι (Q.cs.simple i) * (n * (ι u')⁻¹)⁻¹) *
            ι (F16.longest Q.cs Set.univ) := by group
        _ = (ι (F16.longest Q.cs Set.univ))⁻¹ * ι (Q.cs.simple (D i)) * ι (F16.longest Q.cs Set.univ) := by
          rw [hind i]
        _ = ι ((F16.longest Q.cs Set.univ)⁻¹ * Q.cs.simple (D i) * F16.longest Q.cs Set.univ) := by
          simp only [map_mul, map_inv]
        _ = ι (Q.cs.simple (δ'' i)) := by
          rw [hw0, longest_conj_simple, hδ1]
          rfl
    · show L v = act Q.cs (F16.longest Q.cs Set.univ * phiD Q δ'' hδc.1 u') (dact δ'' v)
      rw [hL3 v hv, dact_act Q hδc u', act_mul]

end FuApiAux

end F52
