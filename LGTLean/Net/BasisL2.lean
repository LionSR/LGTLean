/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import LGTLean.Net.Leakage.DiagonalEnd

/-!
# Unbounded and adjoint operators on square-summable states

Let `b` be a basis, indexed by `X`, of a complex vector space `M`. The states of a lattice gauge
theory with untruncated links are the square-summable combinations of the basis vectors; the
library defines the operators on the finite combinations `M`, a dense subspace of `ℓ²(X)`
(`LGT.toL2`), where they are algebra.

* An operator `H` on `M`, unbounded in general, acts on `ψ ∈ ℓ²(X)` by
  `(H ψ)(x) = ⟨H b_x, ψ⟩` (`ManyBody.actL2`), a finite sum for every `x`. The result is a function
  on `X`; when it is square-summable, `ψ` is in the domain of the adjoint of `H` and this is the
  value of the adjoint. For a symmetric `H` and an eigenvector of its closure it is the eigenvector
  equation.
* The extension to `ℓ²(X)` (`ManyBody.extendL2`) of the adjoint of a bounded operator is the adjoint
  of the extension (`ManyBody.adjoint_extendL2`).

This file mentions no gauge theory and belongs in QICLean. It moves there with
`ManyBody.basisInner` (`LGTLean/Net/BasisInner.lean`).

## Main definitions

* `ManyBody.actL2` — the action of an operator on square-summable functions.

## Main results

* `ManyBody.isL2Bounded_one_of_sum`, `ManyBody.isL2Bounded_one_of_add` — if `Σ_i A_i† A_i = 1`,
  every `A_i` is a contraction.
* `ManyBody.IsL2Bounded.adjoint`, `ManyBody.adjoint_extendL2`.
-/

open LGT
open scoped ENNReal lp ComplexConjugate

noncomputable section

namespace ManyBody

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

theorem norm_sq_toL2 (y : M) : ‖toL2 b y‖ ^ 2 = (basisInner b y y).re := by
  rw [← inner_toL2, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem toL2_basis [DecidableEq X] (x : X) : toL2 b (b x) = lp.single 2 x (1 : ℂ) := by
  refine lp.ext <| funext fun x' ↦ ?_
  rw [toL2_apply, b.repr_self, lp.single_apply, Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-! ### Unbounded operators -/

/-- **The action of an operator on square-summable functions**: `(H ψ)(x) = ⟨H b_x, ψ⟩`. For a
symmetric operator `H`, defined on the states of finite support, this is the action of its
adjoint; the value is a function on `X`, not square-summable in general. -/
def actL2 (H : Module.End ℂ M) (ψ : ℓ²(X, ℂ)) (x : X) : ℂ :=
  inner ℂ (toL2 b (H (b x))) ψ

theorem actL2_sum (H : Module.End ℂ M) {ι : Type*} [Fintype ι] (c : ι → ℂ) (ψ : ι → ℓ²(X, ℂ))
    (x : X) : actL2 b H (∑ i, c i • ψ i) x = ∑ i, c i * actL2 b H (ψ i) x := by
  simp only [actL2, inner_sum, inner_smul_right]

variable {b}

/-- On a state of finite support a symmetric operator acts as given. -/
theorem actL2_toL2 {H : Module.End ℂ M} (hH : IsAdjoint b H H) (y : M) (x : X) :
    actL2 b H (toL2 b y) x = b.repr (H y) x := by
  rw [actL2, inner_toL2, hH, basisInner_basis_left]

/-! ### Bounded operators -/

namespace IsL2Bounded

variable {A A' : Module.End ℂ M} {c : ℝ}

theorem one : IsL2Bounded b (1 : Module.End ℂ M) 1 := fun y ↦ by simp

/-- The adjoint of a bounded operator is bounded by the same constant. -/
theorem adjoint (hc : 0 ≤ c) (hA : IsL2Bounded b A c) (h : IsAdjoint b A A') :
    IsL2Bounded b A' c := fun y ↦ by
  rcases (norm_nonneg (toL2 b (A' y))).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h1 : ‖toL2 b (A' y)‖ ^ 2 ≤ ‖toL2 b (A' y)‖ * (c * ‖toL2 b y‖) := by
    rw [norm_sq_toL2, ← h, ← inner_toL2]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖toL2 b (A (A' y))‖ * ‖toL2 b y‖ ≤ c * ‖toL2 b (A' y)‖ * ‖toL2 b y‖ :=
          mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
      _ = _ := by ring
  rw [sq] at h1
  exact le_of_mul_le_mul_left h1 h0

end IsL2Bounded

/-- **Contractions from a sum**: if `Σ_i A_i† A_i = 1`, then `Σ_i ‖A_i y‖² = ‖y‖²`, so that every
`A_i` is a contraction. The columns of a unitary matrix of operators are of this form. -/
theorem isL2Bounded_one_of_sum {ι : Type*} [Fintype ι] {A A' : ι → Module.End ℂ M}
    (h : ∀ i, IsAdjoint b (A i) (A' i)) (h1 : ∑ i, A' i * A i = 1) (i : ι) :
    IsL2Bounded b (A i) 1 := fun y ↦ by
  rw [one_mul]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have hs : ∑ i, ‖toL2 b (A i y)‖ ^ 2 = ‖toL2 b y‖ ^ 2 := by
    have := congrArg (fun T : Module.End ℂ M ↦ (basisInner b y (T y)).re) h1
    simp only [LinearMap.sum_apply, map_sum, Complex.re_sum, mul_apply_eq_comp,
      one_apply_eq_self] at this
    rw [norm_sq_toL2, ← this]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sq_toL2, h]
  rw [← hs]
  exact Finset.single_le_sum (f := fun i ↦ ‖toL2 b (A i y)‖ ^ 2) (fun i _ ↦ by positivity)
    (Finset.mem_univ i)

/-- **Contractions from a pair**: if `A† A + B† B = 1`, then `A` is a contraction. The two operators
of a fermionic mode are of this form. -/
theorem isL2Bounded_one_of_add {A A' B B' : Module.End ℂ M} (hA : IsAdjoint b A A')
    (hB : IsAdjoint b B B') (h1 : A' * A + B' * B = 1) : IsL2Bounded b A 1 :=
  isL2Bounded_one_of_sum (A := ![A, B]) (A' := ![A', B'])
    (fun i ↦ by fin_cases i <;> [exact hA; exact hB]) (by simpa [Fin.sum_univ_two] using h1) 0

/-- **The extension of the adjoint is the adjoint of the extension.** -/
theorem adjoint_extendL2 {A A' : Module.End ℂ M} {c : ℝ} (hc : 0 ≤ c) (hA : IsL2Bounded b A c)
    (h : IsAdjoint b A A') : ContinuousLinearMap.adjoint (extendL2 b A) = extendL2 b A' := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
  refine (denseRange_toL2 b).induction_on₂
    (p := fun ψ χ ↦ inner ℂ (extendL2 b A' ψ) χ = inner ℂ ψ (extendL2 b A χ))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u v ↦ ?_) ψ χ
  rw [extendL2_toL2 (hA.adjoint hc h), extendL2_toL2 hA, inner_toL2, inner_toL2, h.symm]

end ManyBody
