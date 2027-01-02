/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Iteration
import LGTLean.Net.SchriefferWolff.ClosedDerivation

/-!
# The local Schrieffer–Wolff transformation for a derivation

The recursion of `LGTLean/Net/LocalSchriefferWolff/Iteration.lean` and its bounds use only the local
maps `𝒟` and `𝒮` (`ManyBody.LocalSplitting`). The leading term `N` enters through the commutator
equation `[N, 𝒮(X)] = X - 𝒟(X)` alone. Here `[N, ·]` is replaced by any closed derivation `δ`,
defined on a part of the algebra (`ManyBody.LocalDerivationSplitting`), for instance the commutator
with an unbounded operator. The transformation `Y_n` of a finite region is in the domain of `δ`, and
```
λ δ(Y_n) = Y_n H - (D_n + V_n) Y_n
```
(`ManyBody.LocalDerivationSplitting.rotationOn_mem_graph`), which is
`Y_n (λ N + H) Y_n⁻¹ = λ N + D_n + V_n` if `δ = [N, ·]`; the terms of `D_n` are in the kernel of
`δ`. A bounded leading term is a special case
(`ManyBody.CommutatorSolution.toLocalDerivationSplitting`).

The file states no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, `thm: mainstatic`, lines 795–811, for matrices and `δ = [N, ·]`.

## Main definitions

* `ManyBody.LocalDerivationSplitting`.

## Main results

* `ManyBody.LocalDerivationSplitting.rotationOn_mem_graph`,
  `ManyBody.LocalDerivationSplitting.diagPot_mem_graph`.
-/

open Finset NormedSpace

namespace ManyBody

open Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **A local solution of the equation** `δ_Λ(𝒮(X)) = X - 𝒟(X)`, `δ_Λ(𝒟(X)) = 0` for derivations
`δ_Λ` of the algebra, one for every finite region `Λ`, which need not be defined everywhere. For
`δ_Λ = [N_Λ, ·]` this is `ManyBody.CommutatorSolution`. -/
structure LocalDerivationSplitting (𝔄 : LocalNet ℂ V A) (δ : Finset V → A →ₗ.[ℂ] A) (c : ℝ)
    (M : ℝ := 1) extends LocalSplitting 𝔄 c M where
  /-- `δ(𝒮(X)) = X - 𝒟(X)`. -/
  prim_mem_graph : ∀ ⦃Z Λ : Finset V⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z →
    (prim Z X, X - diag Z X) ∈ (δ Λ).graph
  /-- `δ(𝒟(X)) = 0`. -/
  diag_mem_graph : ∀ ⦃Z Λ : Finset V⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z →
    (diag Z X, 0) ∈ (δ Λ).graph

/-- A solution of the commutator equation for a bounded leading term `N` is a solution for the
derivation `[N, ·]`. -/
noncomputable def CommutatorSolution.toLocalDerivationSplitting {𝔄 : LocalNet ℂ V A}
    {N : Finset V → A} {c M : ℝ} (C : CommutatorSolution 𝔄 N c M) :
    LocalDerivationSplitting 𝔄 (fun Λ ↦ innerDerivation (N Λ)) c M where
  toLocalSplitting := C.toLocalSplitting
  prim_mem_graph Z Λ hZ X hX := by
    rw [mem_graph_innerDerivation, ← neg_sub (C.diag Z X), ← C.lie_prim hZ hX, Ring.lie_def,
      Ring.lie_def, neg_sub]
  diag_mem_graph Z Λ hZ X hX := by
    rw [mem_graph_innerDerivation, Ring.lie_def, (C.commute_diag hZ hX).eq, sub_self]

namespace LocalDerivationSplitting

open LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {δ : Finset V → A →ₗ.[ℂ] A} {c M : ℝ}
  (C : LocalDerivationSplitting 𝔄 δ c M) {lam : ℝ} {H : Finset V → A}

omit [DecidableEq V] in
/-- A local potential whose terms are in the kernel of `𝒟` is a derivative. -/
theorem totalOn_gen_mem_graph {Ψ : Finset V → A} (hΨl : IsLocal 𝔄 Ψ)
    (hΨ : ∀ Z, C.diag Z (Ψ Z) = 0) (Λ : Finset V) :
    (totalOn Λ (C.gen lam Ψ), lam⁻¹ • totalOn Λ Ψ) ∈ (δ Λ).graph := by
  have h : ∀ Z ∈ Λ.powerset, (C.gen lam Ψ Z, lam⁻¹ • Ψ Z) ∈ (δ Λ).graph := fun Z hZ ↦ by
    have h1 := (δ Λ).graph.smul_mem ((lam⁻¹ : ℝ) : ℂ)
      (C.prim_mem_graph (mem_powerset.mp hZ) (hΨl Z))
    rwa [hΨ, sub_zero, Prod.smul_mk, Complex.coe_smul, Complex.coe_smul] at h1
  have h1 := sum_mem h
  have h2 : ∑ Z ∈ Λ.powerset, (C.gen lam Ψ Z, lam⁻¹ • Ψ Z) =
      (totalOn Λ (C.gen lam Ψ), lam⁻¹ • totalOn Λ Ψ) := by
    rw [totalOn, totalOn, smul_sum]
    exact Prod.ext Prod.fst_sum Prod.snd_sum
  rwa [h2] at h1

variable [CompleteSpace A] (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hcl hH

/-- **`D_n` is in the kernel of the derivation**, term by term. -/
theorem diagPot_mem_graph (n : ℕ) {Z Λ : Finset V} (hZ : Z ⊆ Λ) :
    (C.diagPot lam H n Z, 0) ∈ (δ Λ).graph := by
  have h := C.diag_mem_graph hZ (C.isLocal_diagPot (lam := lam) hcl hH n Z)
  rwa [C.diag_diagPot] at h

/-- **The transformation at every order**: `λ δ(Y_n) = Y_n H - (D_n + V_n) Y_n` in every finite
region. For `δ = [N, ·]` this is `Y_n (λ N + H) = (λ N + D_n + V_n) Y_n`. -/
theorem rotationOn_mem_graph (Λ : Finset V) (hδ : IsClosedDerivation (δ Λ)) (n : ℕ) :
    (C.rotationOn lam H Λ n, lam⁻¹ • (C.rotationOn lam H Λ n * totalOn Λ H -
      (totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n)) *
        C.rotationOn lam H Λ n)) ∈ (δ Λ).graph := by
  induction n with
  | zero =>
    have h : totalOn Λ H = totalOn Λ (C.diagPot lam H 0) + totalOn Λ (C.offDiagPot lam H 0) := by
      rw [← totalOn_add, C.diagPot_zero_add]
    have h1 := hδ.one_mem
    rw [rotationOn, one_mul, mul_one, h, sub_self, smul_zero]
    exact h1
  | succ n ih =>
    set Y := C.rotationOn lam H Λ n with hY
    set S := totalOn Λ (C.genPot lam H n) with hS
    set Ψ := totalOn Λ (C.offDiagPot lam H n) with hΨ
    set W := totalOn Λ (adSeries (fun m ↦ ((m + 1).factorial : ℝ)⁻¹) (C.genPot lam H n)
      (C.offDiagPot lam H n)) with hW
    have hΨl := C.isLocal_offDiagPot (lam := lam) hcl hH n
    have hQl := C.isLocal_genPot (lam := lam) hcl hH n
    have h1 : (S, lam⁻¹ • Ψ) ∈ (δ Λ).graph :=
      C.totalOn_gen_mem_graph hΨl (C.diag_offDiagPot n) Λ
    have h2 := hδ.exp_mem_tsum h1
    have h3 : ∑' k, (((k + 1).factorial : ℂ)⁻¹) • (adMap S ^ k) (lam⁻¹ • Ψ) = lam⁻¹ • W := by
      rw [hW, totalOn_adSeries abs_inv_factorial_succ_le hQl hΨl, ← tsum_const_smul'']
      refine tsum_congr fun k ↦ ?_
      have h4 : (fun X ↦ ⁅S, X⁆)^[k] Ψ = (adMap S ^ k) Ψ := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]; rfl
      rw [← hS, ← hΨ, h4, ← Complex.coe_smul (lam⁻¹) Ψ, map_smul, smul_comm, Complex.coe_smul,
        ← Complex.coe_smul (((k + 1).factorial : ℝ)⁻¹)]
      push_cast
      rfl
    rw [h3] at h2
    have h5 := hδ.mul_mem h2 ih
    have hinv : exp (-S) * exp S = 1 := by
      let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
      rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
    convert h5 using 2
    · rfl
    rw [C.totalOn_diagPot_add_offDiagPot_succ hcl hH Λ n, rotationOn, ← hS, ← hΨ, ← hW, ← hY]
    have h6 : exp S * (totalOn Λ (C.diagPot lam H n) + Ψ) * exp (-S) * (exp S * Y) =
        exp S * (totalOn Λ (C.diagPot lam H n) + Ψ) * Y := by
      rw [mul_assoc _ (exp (-S)), ← mul_assoc (exp (-S)), hinv, one_mul]
    rw [sub_mul, h6, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1
    noncomm_ring

end LocalDerivationSplitting

end ManyBody
