/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Continuation
import LGTLean.Net.Pentadiagonal.Propagation

/-!
# The coupled equations as a linear system

Two sequences on `0, …, n` have together `2 n + 2` values. Requiring the coupled five-diagonal
equations in all rows but the last ones, and the equality of the two values at a position `k`,
gives `2 n + 1` linear equations, so there is always a nonzero solution. This file writes the
system as a family of linear maps `system n μ k P θ`, continuous in the deformation parameter `θ`,
whose kernels are the solutions of `Coupled n μ θ k P`. This is the form required by the
continuation theorem for kernels.

It also defines the five-diagonal matrices themselves: `operator n X` is the linear map with the
coefficients `X`, and the equation `operator n X x = -μ y` is the difference equation
`Holds X μ 1 x y i` in all rows.

## Main definitions

* `ManyBody.Pentadiagonal.operator`: the five-diagonal matrix with given coefficients.
* `ManyBody.Pentadiagonal.system`: the linear system.

## Main results

* `ManyBody.Pentadiagonal.system_eq_zero`, `ManyBody.Pentadiagonal.dimension_lt`,
  `ManyBody.Pentadiagonal.continuous_system`.
-/

open Module

noncomputable section

namespace ManyBody.Pentadiagonal

/-- Real sequences on `0, …, n`. -/
abbrev Seq (n : ℕ) := Fin (n + 1) → ℝ

/-- The value of a sequence at the integer `i`, which is zero outside `0, …, n`. -/
def entry (n : ℕ) (i : ℤ) : Seq n →ₗ[ℝ] ℝ :=
  if h : 0 ≤ i ∧ i ≤ n then LinearMap.proj ⟨i.toNat, by omega⟩ else 0

variable {n : ℕ} {k i : ℤ} {X : Rows} {μ θ : ℝ} {P : Bool → Rows}

@[simp] theorem entry_fin (v : Seq n) (j : Fin (n + 1)) : entry n j v = v j := by
  simp [entry, show (j : ℤ) ≤ n by omega]

theorem entry_left (v : Seq n) (h : i < 0) : entry n i v = 0 := by
  simp [entry, not_le.mpr h]

/-- Row `i` of the matrix with coefficients `X`, in which the second forward difference is
multiplied by `θ`, as a linear functional. -/
def rowMap (n : ℕ) (X : Rows) (θ : ℝ) (i : ℤ) : Seq n →ₗ[ℝ] ℝ :=
  (X i).c • (entry n i - entry n (i - 1)) +
  (X i).d • (entry n (i - 1) - entry n (i - 1 - 1)) +
  (X i).s • entry n i -
  ((X i).a • (entry n (i + 1) - entry n (i + 1 - 1)) +
    (θ * (X i).b) • (entry n (i + 2) - entry n (i + 2 - 1)))

/-- The five-diagonal matrix with coefficients `X`, as a linear endomorphism: in row `i` its
entries at the displacements `-2, -1, 1, 2` are `-d, -(c - d), -(a - b), -b`, and its diagonal
entry is `a + c + s`. -/
def operator (n : ℕ) (X : Rows) : Module.End ℝ (Seq n) :=
  LinearMap.pi fun i : Fin (n + 1) ↦ rowMap n X 1 i

/-- Two sequences on `0, …, n`, labelled by `false` and `true`. -/
abbrev Pair (n : ℕ) := Bool → Seq n

/-- The sequence with label `b`, extended by zero to the integers. -/
def extend (v : Pair n) (b : Bool) (i : ℤ) : ℝ := entry n i (v b)

/-- The equation `P x + μ y = 0` in row `i`, with the deformed coefficient, is the difference
equation `Holds`. -/
theorem rowMap_eq (v : Pair n) (b : Bool) :
    rowMap n X θ i (v b) + μ * entry n i (v (!b)) = 0 ↔
      Holds X μ θ (extend v b) (extend v (!b)) i := by
  simp only [Holds, diff, extend, rowMap, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith only [h]

/-- The linear map whose components are the equations in the rows `0, …, n - 1` for both sequences
and the difference of the two values at `k`. -/
def system (n : ℕ) (μ : ℝ) (k : ℤ) (P : Bool → Rows) (θ : ℝ) :
    Pair n →ₗ[ℝ] (Bool → Fin n → ℝ) × ℝ :=
  (LinearMap.pi fun b ↦ LinearMap.pi fun i : Fin n ↦
    (rowMap n (P b) θ i).comp (LinearMap.proj b) +
    μ • ((entry n i).comp (LinearMap.proj (!b)))).prod
    ((entry n k).comp (LinearMap.proj false) - (entry n k).comp (LinearMap.proj true))

/-- The kernel of the system consists of the pairs satisfying `Coupled n μ θ k P`. -/
theorem system_eq_zero (v : Pair n) : system n μ k P θ v = 0 ↔ Coupled n μ θ k P (extend v) := by
  constructor
  · intro h
    refine ⟨fun b ↦ ⟨fun i hi ↦ entry_left _ hi, ?_⟩, sub_eq_zero.mp (congrArg Prod.snd h)⟩
    intro i hi hin
    apply (rowMap_eq v b).mp
    let j : Fin n := ⟨i.toNat, by omega⟩
    rw [show i = (j : ℤ) by unfold j; simp [hi]]
    exact congrArg (fun w : (Bool → Fin n → ℝ) × ℝ ↦ w.1 b j) h
  · intro h
    apply Prod.ext
    · funext b i
      exact (rowMap_eq v b).mpr ((h.partialRows b).row i (by omega) (by omega))
    · exact sub_eq_zero.mpr h.eq

/-- The system has fewer equations than unknowns. -/
theorem dimension_lt (n : ℕ) :
    finrank ℝ ((Bool → Fin n → ℝ) × ℝ) < finrank ℝ (Pair n) := by
  simp [Pair, Seq, finrank_prod, finrank_pi_fintype]
  omega

/-- The system depends continuously on the deformation parameter and the sequences jointly. -/
theorem continuous_system (n : ℕ) (μ : ℝ) (k : ℤ) (P : Bool → Rows) :
    Continuous fun z : ℝ × Pair n ↦ system n μ k P z.1 z.2 := by
  apply Continuous.prodMk
  · refine continuous_pi fun b ↦ continuous_pi fun i ↦ ?_
    change Continuous fun z : ℝ × Pair n ↦
      rowMap n (P b) z.1 i (z.2 b) + μ * entry n i (z.2 (!b))
    simp only [rowMap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  · change Continuous fun z : ℝ × Pair n ↦ entry n k (z.2 false) - entry n k (z.2 true)
    fun_prop

end ManyBody.Pentadiagonal
