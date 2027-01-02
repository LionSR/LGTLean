/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EvenCount

/-!
# Multiplying local tests for the number of low levels

Suppose a test vector is specified by one choice of position in
each of p cells. The absolute value of each Gram entry is bounded
by a product of local comparison kernels. If the mean row sum of
each kernel is at most θ, and all test vectors have spectral weight
at least c in a given window, the dimension of that window is at
least c / θᵖ. In particular a lower bound of order αᵖ on the two-time
autocorrelations gives an exponential count whenever α > θ and
the high-energy tail is negligible.

No tensor-product decomposition of the physical Hilbert space, and
no independence of tests in disjoint cells, is assumed.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype D] {m : ℕ} {u t c α θ Λ : ℝ}

theorem count_products (z : (D → Y) → X → ℝ)
    (B : D → Y → Y → ℝ) (v : Fin m → X → ℝ) (W : Finset (Fin m))
    (hB : ∀ i x y, 0 ≤ B i x y)
    (hrow : ∀ i x, ∑ y, B i x y ≤ Fintype.card Y * θ)
    (hgram : ∀ x y, |∑ s, z x s * z y s| ≤ ∏ i, B i (x i) (y i))
    (hv : ∀ j ∈ W, ∑ s, v j s ^ 2 = 1)
    (hc : ∀ x, c ≤ ∑ j ∈ W, (∑ s, z x s * v j s) ^ 2) :
    c ≤ (W.card : ℝ) * θ ^ Fintype.card D := by
  classical
  let n : ℝ := Fintype.card (D → Y)
  have hn : 0 < n := by unfold n; positivity
  have hs (x) : ∑ y, |∑ s, z x s * z y s| ≤ n * θ ^ Fintype.card D := by
    refine (sum_le_sum (s := univ) (fun y _ ↦ hgram x y)).trans ?_
    rw [← Fintype.prod_sum (κ := fun _ ↦ Y) (fun i y ↦ B i (x i) y)]
    refine (prod_le_prod₀ (fun i _ ↦ sum_nonneg fun y _ ↦ hB i (x i) y)
      (fun i _ ↦ hrow i (x i))).trans_eq ?_
    simp only [n, Fintype.card_fun, prod_const, card_univ, mul_pow, Nat.cast_pow]
  have hu := sum_le_sum (s := W) fun j hj ↦ sum_inner_sq_le_abs_row z (v j) _ (hv j hj) hs
  rw [sum_comm, sum_const, nsmul_eq_mul] at hu
  have hl := (sum_le_sum (s := univ) (fun x _ ↦ hc x)).trans hu
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm (W.card : ℝ)] at hl
  exact (mul_le_mul_iff_right₀ hn).mp hl

/-- Two-time correlations imply a lower bound on the dimension of
an energy window. Energies have the sign convention of twistedMatrix,
so the window begins at the top eigenvalue Λ and extends down by u. -/
theorem count_product_spectrum (z : (D → Y) → X → ℝ)
    (B : D → Y → Y → ℝ) (v : Fin m → X → ℝ) (e : Fin m → ℝ)
    (hB : ∀ i x y, 0 ≤ B i x y)
    (hrow : ∀ i x, ∑ y, B i x y ≤ Fintype.card Y * θ)
    (hgram : ∀ x y, |∑ s, z x s * z y s| ≤ ∏ i, B i (x i) (y i))
    (hv : ∀ j, ∑ s, v j s ^ 2 = 1)
    (he : ∀ j, e j ≤ Λ)
    (hz : ∀ x, ∑ j, (∑ s, z x s * v j s) ^ 2 = 1)
    (ht : 0 ≤ t) (u : ℝ)
    (ha : ∀ x, α ^ Fintype.card D ≤
      ∑ j, Real.exp (t * (e j - Λ)) * (∑ s, z x s * v j s) ^ 2) :
    α ^ Fintype.card D - Real.exp (-(u * t)) ≤
      ((univ.filter fun j ↦ Λ - u ≤ e j).card : ℝ) * θ ^ Fintype.card D := by
  refine count_products z B v _ hB hrow hgram (fun j _ ↦ hv j) fun x ↦ ?_
  exact sub_le_iff_le_add.mpr ((ha x).trans
    (spectral_upper e (fun j ↦ ∑ s, z x s * v j s) ht he (hz x)))

end LGT.Ising.Boundary
