/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EvenCount

/-!
# Counting eigenvalues in an interval by families of product form

Let `D` be a finite set of cells and `Y` a finite set of positions, and let `z_x`, for `x : D → Y`,
be vectors whose Gram matrix satisfies `|⟨z_x, z_y⟩| ≤ ∏_{i ∈ D} B_i(x_i, y_i)` with kernels
`B_i ≥ 0`, `∑_{y'} B_i(y, y') ≤ |Y| θ` for every `y`. Let `W` be a finite family of normalized
vectors `v_j`. If each `z_x` satisfies `∑_{j ∈ W} ⟨z_x, v_j⟩² ≥ c`, then `c ≤ |W| θ^|D|`. This
follows from Schur's test for each `v_j`, by summing over all `|Y|^|D|` choices `x`.

Let `θ > 0`, `t ≥ 0`, and let the `v_j` have numbers `e_j ≤ Λ`, in the application the eigenvalues
of eigenvectors, and satisfy `∑_j ⟨z_x, v_j⟩² = 1` for every `x`. Then autocorrelations
`∑_j e^{t (e_j − Λ)} ⟨z_x, v_j⟩² ≥ α^|D|` give at least `(α^|D| − e^{−ut})/θ^|D|` eigenvalues in
`[Λ − u, Λ]`. This is exponentially large in the number of cells if `α > θ` and the last term is
negligible. Neither a tensor product structure nor independence of the cells is assumed.

## Main results

* `LGT.Ising.Boundary.count_products`: the bound on the number of vectors.
* `LGT.Ising.Boundary.count_product_spectrum`: the bound on the number of eigenvalues.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype D] {m : ℕ} {u t c α θ Λ : ℝ}

/-- Let `|⟨z_x, z_y⟩| ≤ ∏_i B_i(x_i, y_i)` for `x, y : D → Y`, where `B_i ≥ 0` and each row sum of
`B_i` is at most `|Y| θ`. If the vectors `v_j`, `j ∈ W`, have norm one and
`∑_{j ∈ W} ⟨z_x, v_j⟩² ≥ c` for every `x`, then `c ≤ |W| θ^|D|`. -/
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

/-- Let `z_x` be as above, let the vectors `v_j` have norm one with `∑_j ⟨z_x, v_j⟩² = 1` for every
`x`, and let `e_j ≤ Λ`. If `∑_j e^{t (e_j − Λ)} ⟨z_x, v_j⟩² ≥ α^|D|` for some `t ≥ 0` and every `x`,
then for every real `u` one has `α^|D| − e^{−ut} ≤ N θ^|D|`, where `N` is the number of `j` with
`e_j ≥ Λ − u`. -/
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
