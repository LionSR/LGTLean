/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The baryon operators of a lattice gauge theory with fermions

Let the matter of a vertex be canonical fermions with the colours `n`. The product
`B†_x = ∏_a ψ†_{x,a}` of the creation operators of all colours at a vertex, with their
Jordan–Wigner strings (`LGT.GaugeSystem.baryonCreation`), is the baryon with all quarks at `x`; for
three colours it is `ψ†_1 ψ†_2 ψ†_3 = (1/3!) ε_{abc} ψ†_a ψ†_b ψ†_c`. A gauge transformation
multiplies it by the determinant (`LGT.GaugeSystem.conj_gauge_baryonCreation`). So it is gauge
invariant for `SU(N)`, and no Wilson line is needed between the baryon at `x` and the antibaryon at
`y`.

For an odd number of colours `B†_x` is odd. The pair `B†_x B_y` is even for every number of colours.
-/

open Matrix

noncomputable section

namespace LGT

/-! ### Products of anticommuting elements -/

section Lift

variable {n A : Type*} [Fintype n] [LinearOrder n] [Ring A] [Algebra ℂ A]

/-- The product of the elements `u_a` over all colours in their order. -/
def colourProduct (u : n → A) : A :=
  (List.ofFn fun i ↦ u ((Finset.univ : Finset n).orderEmbOfFin rfl i)).prod

theorem map_colourProduct {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (u : n → A) :
    f (colourProduct u) = colourProduct (f ∘ u) := by
  rw [colourProduct, map_list_prod, List.map_ofFn]
  rfl

omit [LinearOrder n] in
private theorem linearCombination_mul_self {u : n → A} (hu : ∀ a b, u a * u b + u b * u a = 0)
    (v : n → ℂ) : Fintype.linearCombination ℂ u v * Fintype.linearCombination ℂ u v = 0 := by
  rw [Fintype.linearCombination_apply]
  set S := (∑ a, v a • u a) * ∑ a, v a • u a with hS
  have h1 : S = ∑ a, ∑ b, (v a * v b) • (u a * u b) := by
    rw [hS, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ smul_mul_smul_comm _ _ _ _
  have h2 : S = ∑ a, ∑ b, (v a * v b) • (u b * u a) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm (v b)]
  have h3 : S + S = 0 := by
    nth_rw 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [← smul_add, hu, smul_zero]
  have h4 : (2 : ℂ) • S = 0 := by rw [two_smul, h3]
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- **The product of anticommuting elements transforms with the determinant.** -/
theorem colourProduct_eq_det_smul {u u' : n → A} (hu : ∀ a b, u a * u b + u b * u a = 0)
    (M : Matrix n n ℂ) (h : ∀ a, u' a = ∑ b, M b a • u b) :
    colourProduct u' = M.det • colourProduct u := by
  let Φ : ExteriorAlgebra ℂ (n → ℂ) →ₐ[ℂ] A :=
    ExteriorAlgebra.lift ℂ ⟨Fintype.linearCombination ℂ u, linearCombination_mul_self hu⟩
  have hι (v : n → ℂ) : Φ (ExteriorAlgebra.ι ℂ v) = Fintype.linearCombination ℂ u v :=
    ExteriorAlgebra.lift_ι_apply ℂ _ _ v
  let e : Fin (Finset.univ : Finset n).card ≃ n :=
    Equiv.ofBijective (Finset.univ.orderEmbOfFin rfl) ⟨(Finset.univ.orderEmbOfFin rfl).injective,
      fun a ↦ by
        have hr := Finset.range_orderEmbOfFin (Finset.univ : Finset n) rfl
        exact (Set.ext_iff.1 hr a).2 (Finset.mem_univ a)⟩
  let b : Module.Basis (Fin (Finset.univ : Finset n).card) ℂ (n → ℂ) :=
    (Pi.basisFun ℂ n).reindex e.symm
  have hb (i : Fin (Finset.univ : Finset n).card) :
      b i = (Pi.single (Finset.univ.orderEmbOfFin rfl i) 1 : n → ℂ) := by
    dsimp only [b]
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]
    rfl
  let F : AlternatingMap ℂ (n → ℂ) A (Fin (Finset.univ : Finset n).card) :=
    Φ.toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ _)
  have hFu : F b = colourProduct u := by
    simp only [F, LinearMap.compAlternatingMap_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, colourProduct]
    congr 1
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    rw [Function.comp_apply, hι, hb, Fintype.linearCombination_apply_single, one_smul]
  have hFu' : F (Matrix.toLin' M ∘ b) = colourProduct u' := by
    simp only [F, LinearMap.compAlternatingMap_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, colourProduct]
    congr 1
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, hι, hb, h, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hFdet : F = b.det.smulRight (F b) := by
    refine Module.Basis.ext_alternating b fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin (Finset.univ : Finset n).card) :=
      Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change F (b ∘ σ) = b.det (b ∘ σ) • F b
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self, smul_assoc,
      one_smul]
  rw [← hFu', hFdet, AlternatingMap.smulRight_apply, hFu, Module.Basis.det_comp,
    Module.Basis.det_self, mul_one, Matrix.toLin'_apply', Matrix.det_mulVecLin]

end Lift

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] [Ring 𝒜] [Algebra ℂ 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)
  [LinearOrder V] [Fintype V]

/-- **The creation operator of a baryon** at a vertex, `∏_a ψ†_{x,a}`. -/
def baryonCreation (x : V) : 𝒜 := colourProduct (S.jwCreation τ x)

/-- **The annihilation operator of a baryon** at a vertex, `∏_a ψ_{y,a}`. -/
def baryonAnnihilation (y : V) : 𝒜 := colourProduct (S.jwAnnihilation τ y)

variable {τ} [Fintype E] (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hτ hc

/-- A gauge transformation multiplies the creation operator of a baryon by the determinant. -/
theorem conj_gauge_baryonCreation (g : V → G) (x : V) :
    conjAlgEquiv ℂ (S.gauge g) (S.baryonCreation τ x) = (D (g x)).det • S.baryonCreation τ x := by
  refine (map_colourProduct (conjAlgEquiv ℂ (S.gauge g)).toAlgHom _).trans
    (colourProduct_eq_det_smul (S.jwCreation_anticomm hτ hc x x) _ fun a ↦ ?_)
  refine (congrFun (S.conj_gauge_jwCreation (fun v ↦ (hτ v).mem_invariants) g x) a).trans ?_
  simp only [Matrix.vecMul, dotProduct, liftMatrix_apply]
  exact Finset.sum_congr rfl fun b _ ↦ (Algebra.commutes _ _).symm.trans
    (Algebra.smul_def _ _).symm

theorem conj_gauge_baryonAnnihilation (g : V → G) (y : V) :
    conjAlgEquiv ℂ (S.gauge g) (S.baryonAnnihilation τ y) =
      (D (g y)⁻¹).det • S.baryonAnnihilation τ y := by
  refine (map_colourProduct (conjAlgEquiv ℂ (S.gauge g)).toAlgHom _).trans ?_
  rw [← Matrix.det_transpose]
  refine colourProduct_eq_det_smul (S.jwAnnihilation_anticomm hτ hc y y) _ fun a ↦ ?_
  refine (congrFun (S.conj_gauge_jwAnnihilation (fun v ↦ (hτ v).mem_invariants) g y) a).trans ?_
  simp only [Matrix.mulVec, dotProduct, liftMatrix_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun b _ ↦ (Algebra.smul_def _ _).symm

/-- **A baryon at `x` and an antibaryon at `y` are gauge invariant together** if the group acts by
matrices of determinant one, without a Wilson line between them. -/
theorem conj_gauge_baryonPair (hD : ∀ g, (D g).det = 1) (g : V → G) (x y : V) :
    conjAlgEquiv ℂ (S.gauge g) (S.baryonCreation τ x * S.baryonAnnihilation τ y) =
      S.baryonCreation τ x * S.baryonAnnihilation τ y := by
  rw [map_mul, S.conj_gauge_baryonCreation hτ hc, S.conj_gauge_baryonAnnihilation hτ hc, hD, hD,
    one_smul, one_smul]

end GaugeSystem

end LGT

end
