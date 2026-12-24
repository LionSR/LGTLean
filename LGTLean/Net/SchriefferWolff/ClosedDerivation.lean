/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.AdjointSeries
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Closed derivations, and the block-diagonalizing equation

The Schrieffer–Wolff transformation of `H₀ + V` uses the unperturbed operator `H₀` only through
the commutator `[H₀, ·]`. If `H₀` is unbounded, or if the algebra describes an infinite system in
which there is no element `H₀`, this commutator is a closed derivation `δ`: a linear map defined on
a subalgebra, with closed graph and with `δ(X Y) = δ(X) Y + X δ(Y)`
(`ManyBody.IsClosedDerivation`). For a bounded `H₀` it is `ManyBody.innerDerivation H₀`, defined
everywhere. For a closed operator `H₀` on a Hilbert space the domain consists of the bounded
operators `X` that map the domain of `H₀` to itself with `H₀ X - X H₀` bounded there, see
`LGTLean.Net.SchriefferWolff.UnboundedOperator`.

The main result is the block-diagonalizing equation for a closed derivation. If `S` with
`‖S‖ ≤ 1 / 2` is in the domain and `δ(S) = -[D, S] + (ad S) coth (ad S) (W)`, then `e^S` is in the
domain and
```
δ(e^S) = e^S (D + W) - (D + tanh (ad S / 2) (W)) e^S.
```
For `δ = [H₀, ·]` this is `e^S (H₀ + D + W) = (H₀ + D + tanh (ad S / 2) (W)) e^S`.

The proof is Duhamel's formula `δ(e^S) = Σ_k (ad S)^k (δ(S)) / (k + 1)! · e^S` and the identity
`((e^x - 1) / x) x coth x = e^x - tanh (x / 2)` of power series.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `offH3` (line 913) and `Heff` (line 981), in finite dimension. Closed
derivations: Bratteli and Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
section 3.2.

## Main definitions

* `ManyBody.IsClosedDerivation` — closed derivations with `1` in the domain, with values in a
  bimodule.
* `ManyBody.innerDerivation` — `X ↦ [H₀, X]`.
* `ManyBody.IsSkewSymmetric` — `δ(X*) = -δ(X)*`.

## Main results

* `ManyBody.IsClosedDerivation.exp_mem_tsum`, `ManyBody.IsClosedDerivation.exp_mem` — Duhamel's
  formula.
* `ManyBody.IsClosedDerivation.exp_mem_of_eq` — the block-diagonalizing equation.
-/

open PowerSeries Finset
open scoped Nat

namespace ManyBody

/-! ### Closed derivations -/

section Def

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [Module Aᵐᵒᵖ E]

/-- **A closed derivation** `δ` of the algebra `A` with values in a bimodule `E`, defined on a
subspace: the graph is closed, `δ(1) = 0`, and the domain contains the products of its elements,
with `δ(X Y) = δ(X) Y + X δ(Y)`. The case `E = A` is that of a derivation of `A`
(`ManyBody.IsClosedDerivation.mul_mem`). -/
structure IsClosedDerivation (δ : A →ₗ.[ℂ] E) : Prop where
  /-- The graph is closed. -/
  isClosed : δ.IsClosed
  /-- `δ(1) = 0`. -/
  one_mem : ((1 : A), (0 : E)) ∈ δ.graph
  /-- The Leibniz rule. -/
  leibniz {X Y : A} {X' Y' : E} (hX : (X, X') ∈ δ.graph) (hY : (Y, Y') ∈ δ.graph) :
    (X * Y, MulOpposite.op Y • X' + X • Y') ∈ δ.graph

/-- The Leibniz rule for a derivation of `A`. -/
theorem IsClosedDerivation.mul_mem {δ : A →ₗ.[ℂ] A} (hδ : IsClosedDerivation δ) {X X' Y Y' : A}
    (hX : (X, X') ∈ δ.graph) (hY : (Y, Y') ∈ δ.graph) : (X * Y, X' * Y + X * Y') ∈ δ.graph :=
  hδ.leibniz hX hY

/-- **The derivation `X ↦ [H₀, X]`** of an element `H₀`, defined everywhere. -/
noncomputable def innerDerivation (H₀ : A) : A →ₗ.[ℂ] A :=
  (adMap H₀ : A →ₗ[ℂ] A).toPMap ⊤

theorem mem_graph_innerDerivation {H₀ X Y : A} :
    (X, Y) ∈ (innerDerivation H₀).graph ↔ ⁅H₀, X⁆ = Y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, h⟩
    exact h
  · intro h
    exact ⟨⟨X, trivial⟩, rfl, h⟩

theorem isClosedDerivation_inner (H₀ : A) : IsClosedDerivation (innerDerivation H₀) where
  isClosed := by
    have h : ((innerDerivation H₀).graph : Set (A × A)) = {x | adMap H₀ x.1 = x.2} := by
      ext ⟨X, Y⟩
      exact mem_graph_innerDerivation
    rw [LinearPMap.IsClosed, h]
    exact isClosed_eq ((adMap H₀).continuous.comp continuous_fst) continuous_snd
  one_mem := mem_graph_innerDerivation.mpr (by rw [Ring.lie_def, mul_one, one_mul, sub_self])
  leibniz hX hY := by
    rw [mem_graph_innerDerivation] at *
    rw [← hX, ← hY]
    simp only [Ring.lie_def, op_smul_eq_mul, smul_eq_mul]
    noncomm_ring

omit [Module A E] [Module Aᵐᵒᵖ E] in
/-- The sum of a convergent series of elements of the graph is in the graph. -/
theorem _root_.LinearPMap.IsClosed.hasSum_mem {δ : A →ₗ.[ℂ] E} (hδ : δ.IsClosed) {ι : Type*}
    {f : ι → A} {g : ι → E} {X : A} {Y : E} (hf : HasSum f X) (hg : HasSum g Y)
    (h : ∀ i, (f i, g i) ∈ δ.graph) : (X, Y) ∈ δ.graph :=
  hδ.mem_of_tendsto (hf.prodMk hg) (.of_forall fun _ ↦ sum_mem fun i _ ↦ h i)

/-- **Skew-symmetry** `δ(X*) = -δ(X)*`, which the commutator with a self-adjoint operator has. -/
def IsSkewSymmetric [StarRing A] (δ : A →ₗ.[ℂ] A) : Prop :=
  ∀ ⦃X Y : A⦄, (X, Y) ∈ δ.graph → (star X, -star Y) ∈ δ.graph

theorem isSkewSymmetric_inner [StarRing A] {H₀ : A} (hH : IsSelfAdjoint H₀) :
    IsSkewSymmetric (innerDerivation H₀) := by
  intro X Y h
  rw [mem_graph_innerDerivation] at *
  rw [← h, Ring.lie_def, Ring.lie_def, star_sub, star_mul, star_mul, hH.star_eq, neg_sub]

end Def

/-! ### Duhamel's formula -/

/-- The power series of `(e^x - 1) / x`. -/
noncomputable def expDivSeries : ℝ⟦X⟧ := .mk fun n ↦ ((n + 1)! : ℝ)⁻¹

private theorem X_mul_expDivSeries : X * expDivSeries = exp ℝ - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [expDivSeries, coeff_succ_X_mul, coeff_exp, coeff_one]

theorem isAbsSummable_expDivSeries : IsAbsSummable expDivSeries := by
  have h : Summable fun n : ℕ ↦ ((n + 1)! : ℝ)⁻¹ := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial 1)
    simpa using this
  refine h.congr fun n ↦ ?_
  rw [expDivSeries, coeff_mk, abs_of_nonneg (by positivity)]

/-- `((e^x - 1) / x) x coth x = e^x - tanh (x / 2)`. -/
private theorem expDivSeries_mul_cothSeries :
    expDivSeries * cothSeries + tanhSeries = exp ℝ := by
  have h0 : sinhSeries ≠ 0 := fun h ↦ by
    have := congrArg (coeff 1) h
    simp [sinhSeries] at this
  refine mul_right_cancel₀ h0 ?_
  have h1 : expDivSeries * cothSeries * sinhSeries = (exp ℝ - 1) * coshSeries := by
    rw [← X_mul_sinhcSeries, ← X_mul_expDivSeries, ← sinhcSeries_mul_cothSeries]
    ring
  have h2 : sinhSeries * sinhSeries = coshSeries * coshSeries - 1 := by
    have h3 : tanhSeries * (coshSeries + 1) = sinhSeries := by
      rw [mul_add, tanhSeries_mul_coshSeries, mul_one, sub_add_cancel]
    calc sinhSeries * sinhSeries = tanhSeries * sinhSeries * (coshSeries + 1) := by
          rw [mul_right_comm, h3]
      _ = _ := by rw [tanhSeries_mul_sinhSeries]; ring
  rw [add_mul, h1, tanhSeries_mul_sinhSeries, ← coshSeries_add_sinhSeries]
  linear_combination -h2

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {δ : A →ₗ.[ℂ] A}

/-- The derivation of `Sⁿ / n!`, sorted by the number of commutators. -/
private theorem IsClosedDerivation.pow_mem (hδ : IsClosedDerivation δ) {S S' : A}
    (hS : (S, S') ∈ δ.graph) (n : ℕ) :
    (((n + 1)! : ℂ)⁻¹ • S ^ (n + 1), ∑ ij ∈ antidiagonal n,
      (((ij.1 + 1)! : ℂ)⁻¹ • (adMap S ^ ij.1) S') * ((ij.2 ! : ℂ)⁻¹ • S ^ ij.2)) ∈ δ.graph := by
  set a : ℕ → A := fun k ↦ ((k + 1)! : ℂ)⁻¹ • (adMap S ^ k) S' with ha
  set e : ℕ → A := fun m ↦ (m ! : ℂ)⁻¹ • S ^ m with he
  have hfac : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * ((k + 1)! : ℂ)⁻¹ = (k ! : ℂ)⁻¹ := fun k ↦ by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr
      (Nat.succ_ne_zero k))]
  have hSe : ∀ m, S * e m = ((m + 1 : ℕ) : ℂ) • e (m + 1) := fun m ↦ by
    rw [he]
    simp only
    rw [mul_smul_comm, ← pow_succ', smul_smul, hfac]
  have hSa : ∀ k, S * a k = a k * S + ((k + 2 : ℕ) : ℂ) • a (k + 1) := fun k ↦ by
    have h1 : ((k + 2 : ℕ) : ℂ) • a (k + 1) = ((k + 1)! : ℂ)⁻¹ • ⁅S, (adMap S ^ k) S'⁆ := by
      rw [ha]
      simp only
      rw [smul_smul, hfac (k + 1), pow_succ', mul_apply_eq_comp, adMap_apply]
    rw [h1, ha]
    simp only
    rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_add]
    congr 1
    abel
  change (e (n + 1), ∑ ij ∈ antidiagonal n, a ij.1 * e ij.2) ∈ δ.graph
  have ha0 : a 0 = S' := by simp [a]
  have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = S := by simp [e]
  clear_value a e
  induction n with
  | zero => simpa [ha0, he0, he1] using hS
  | succ n ih =>
    have h1 := hδ.mul_mem hS ih
    have h2 : S' * e (n + 1) + S * ∑ ij ∈ antidiagonal n, a ij.1 * e ij.2 =
        ((n + 2 : ℕ) : ℂ) • ∑ ij ∈ antidiagonal (n + 1), a ij.1 * e ij.2 := by
      have h3 : S * ∑ ij ∈ antidiagonal n, a ij.1 * e ij.2 =
          ∑ ij ∈ antidiagonal n, a ij.1 * (((ij.2 + 1 : ℕ) : ℂ) • e (ij.2 + 1)) +
          ∑ ij ∈ antidiagonal n, (((ij.1 + 2 : ℕ) : ℂ) • a (ij.1 + 1)) * e ij.2 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ij _ ↦ ?_
        rw [← mul_assoc, hSa, add_mul, mul_assoc, hSe]
      have h4 : ((n + 2 : ℕ) : ℂ) • ∑ ij ∈ antidiagonal (n + 1), a ij.1 * e ij.2 =
          ∑ ij ∈ antidiagonal (n + 1), a ij.1 * (((ij.2 : ℕ) : ℂ) • e ij.2) +
          ∑ ij ∈ antidiagonal (n + 1), (((ij.1 + 1 : ℕ) : ℂ) • a ij.1) * e ij.2 := by
        rw [smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ij hij ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, ← add_smul, ← Nat.cast_add]
        congr 2
        have := mem_antidiagonal.mp hij
        omega
      have h5 : ∑ ij ∈ antidiagonal (n + 1), a ij.1 * (((ij.2 : ℕ) : ℂ) • e ij.2) =
          ∑ ij ∈ antidiagonal n, a ij.1 * (((ij.2 + 1 : ℕ) : ℂ) • e (ij.2 + 1)) := by
        rw [Nat.sum_antidiagonal_succ']
        simp
      have h6 : ∑ ij ∈ antidiagonal (n + 1), (((ij.1 + 1 : ℕ) : ℂ) • a ij.1) * e ij.2 =
          S' * e (n + 1) +
          ∑ ij ∈ antidiagonal n, (((ij.1 + 2 : ℕ) : ℂ) • a (ij.1 + 1)) * e ij.2 := by
        rw [Nat.sum_antidiagonal_succ, ha0, Nat.cast_one, one_smul]
      rw [h3, h4, h5, h6]
      abel
    rw [h2, hSe] at h1
    have h7 := δ.graph.smul_mem ((n + 2 : ℕ) : ℂ)⁻¹ h1
    have h8 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Prod.smul_mk, smul_smul, smul_smul, inv_mul_cancel₀ h8, one_smul, one_smul] at h7

variable [CompleteSpace A]

omit [CompleteSpace A] in
theorem norm_adMap_pow_apply_le_pow (S : A) (k : ℕ) (Y : A) :
    ‖(adMap S ^ k) Y‖ ≤ ‖adMap S‖ ^ k * ‖Y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact ((adMap S).le_opNorm _).trans (by gcongr)

omit [CompleteSpace A] in
/-- The series `Σ_k (ad S)^k (Y) / (k + 1)!` converges absolutely. -/
theorem summable_norm_adMap_pow_div (S Y : A) :
    Summable fun k ↦ ‖(((k + 1)! : ℂ)⁻¹) • (adMap S ^ k) Y‖ := by
  refine ((Real.summable_pow_div_factorial ‖adMap S‖).mul_right ‖Y‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
  have h1 : ((k + 1)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ := by
    gcongr
    exact k.le_succ
  have h2 := norm_adMap_pow_apply_le_pow S k Y
  gcongr

/-- **Duhamel's formula** `δ(e^S) = Σ_k (ad S)^k (δ(S)) / (k + 1)! · e^S`, for every `S` in the
domain. -/
theorem IsClosedDerivation.exp_mem_tsum (hδ : IsClosedDerivation δ) {S S' : A}
    (hS : (S, S') ∈ δ.graph) :
    (NormedSpace.exp S,
      (∑' k, (((k + 1)! : ℂ)⁻¹) • (adMap S ^ k) S') * NormedSpace.exp S) ∈ δ.graph := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S
  have hs1 : Summable fun n ↦ ‖((n ! : ℂ)⁻¹) • S ^ n‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) S
  have hs2 := summable_norm_adMap_pow_div S S'
  have h3 := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs2 hs1).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs2 hs1, h1.tsum_eq] at h3
  have h4 := (hasSum_nat_add_iff' 1).mpr h1
  have h5 := hδ.isClosed.hasSum_mem h4 h3 fun n ↦ hδ.pow_mem hS n
  have h7 := δ.graph.add_mem h5 hδ.one_mem
  simpa using h7

/-- Duhamel's formula with the value of the power series of `(e^x - 1) / x`, for
`‖S‖ ≤ 1 / 2`. -/
theorem IsClosedDerivation.exp_mem (hδ : IsClosedDerivation δ) {S S' : A} (hn : ‖S‖ ≤ 1 / 2)
    (hS : (S, S') ∈ δ.graph) :
    (NormedSpace.exp S, evalSeries expDivSeries (adMap S) S' * NormedSpace.exp S) ∈ δ.graph := by
  rw [← (hasSum_evalSeries_adMap hn isAbsSummable_expDivSeries S').tsum_eq]
  simpa [expDivSeries] using hδ.exp_mem_tsum hS

/-- **The block-diagonalizing equation.** If `δ(S) = -[D, S] + (ad S) coth (ad S) (W)` and
`‖S‖ ≤ 1 / 2`, then `δ(e^S) = e^S (D + W) - (D + tanh (ad S / 2) (W)) e^S`. Source:
arXiv:1105.0675, `offH3` (line 913) and `Heff` (line 981), for `δ = [H₀, ·]`. -/
theorem IsClosedDerivation.exp_mem_of_eq (hδ : IsClosedDerivation δ) {S D W : A}
    (hn : ‖S‖ ≤ 1 / 2)
    (hS : (S, -⁅D, S⁆ + evalSeries cothSeries (adMap S) W) ∈ δ.graph) :
    (NormedSpace.exp S, NormedSpace.exp S * (D + W) -
      (D + evalSeries tanhSeries (adMap S) W) * NormedSpace.exp S) ∈ δ.graph := by
  have hT := norm_adMap_pow_le hn
  have h1 := hδ.exp_mem hn hS
  have h2 : evalSeries expDivSeries (adMap S) (-⁅D, S⁆) =
      NormedSpace.exp S * D * NormedSpace.exp (-S) - D := by
    have h3 : evalSeries expDivSeries (adMap S) * adMap S + 1 = NormedSpace.exp (adMap S) := by
      rw [← evalSeries_exp, ← sub_add_cancel (exp ℝ) 1, ← X_mul_expDivSeries, mul_comm X,
        evalSeries_add hT ?_ isAbsSummable_one, evalSeries_one,
        evalSeries_mul hT isAbsSummable_expDivSeries isAbsSummable_X, evalSeries_X]
      refine (summable_nat_add_iff 1).mp ?_
      simp only [coeff_succ_mul_X]
      exact isAbsSummable_expDivSeries
    have h4 : -⁅D, S⁆ = adMap S D := by rw [adMap_apply, Ring.lie_def, Ring.lie_def, neg_sub]
    have h5 := congrArg (fun T : A →L[ℂ] A ↦ T D) h3
    simp only [add_apply, mul_apply_eq_comp, one_apply_eq_self, exp_adMap_apply] at h5
    rw [h4, ← h5, add_sub_cancel_right]
  have h3 : evalSeries expDivSeries (adMap S) (evalSeries cothSeries (adMap S) W) =
      NormedSpace.exp S * W * NormedSpace.exp (-S) - evalSeries tanhSeries (adMap S) W := by
    have h4 : evalSeries expDivSeries (adMap S) * evalSeries cothSeries (adMap S) +
        evalSeries tanhSeries (adMap S) = NormedSpace.exp (adMap S) := by
      have h5 : IsAbsSummable (expDivSeries * cothSeries) := by
        have h6 : expDivSeries * cothSeries = exp ℝ + -tanhSeries := by
          rw [← expDivSeries_mul_cothSeries, add_neg_cancel_right]
        rw [h6]
        refine (isAbsSummable_exp.add isAbsSummable_tanhSeries).of_nonneg_of_le
          (fun _ ↦ abs_nonneg _) fun n ↦ ?_
        rw [map_add, map_neg, ← abs_neg (coeff n tanhSeries)]
        exact abs_add_le _ _
      rw [← evalSeries_mul hT isAbsSummable_expDivSeries isAbsSummable_cothSeries,
        ← evalSeries_add hT h5 isAbsSummable_tanhSeries, expDivSeries_mul_cothSeries,
        evalSeries_exp]
    have h5 := congrArg (fun T : A →L[ℂ] A ↦ T W) h4
    simp only [add_apply, mul_apply_eq_comp, exp_adMap_apply] at h5
    rw [← h5, add_sub_cancel_right]
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h4 : NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl S)), neg_add_cancel,
      NormedSpace.exp_zero]
  convert h1 using 2
  rw [map_add, h2, h3]
  have h5 : ∀ Y : A, NormedSpace.exp S * Y * NormedSpace.exp (-S) * NormedSpace.exp S =
      NormedSpace.exp S * Y := fun Y ↦ by rw [mul_assoc, h4, mul_one]
  rw [add_mul (_ - D), sub_mul _ D, sub_mul _ _ (NormedSpace.exp S), h5, h5]
  noncomm_ring

end ManyBody
