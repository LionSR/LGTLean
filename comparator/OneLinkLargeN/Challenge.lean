/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The large-`N` form of the one-link integral of `SU(N)`

Borisenko, Chelnokov and Voloshyn, arXiv:2008.00773, write the one-link integral of `SU(N)` as a sum
over the determinant charge `q`; the term with charge `q` contains the function
```
H_N(h, q) = Σ_r (N h / 2)^{2r} B_N(r, q) / r!                                      (`Hfunct1`)
```
with coefficients `B_N(r, q)` that are sums of determinants of inverse factorials. The source says:
"In reality, we *conjecture* that the following expression
```
H_N(h, q) = exp [N² (h² / 4 - P(x))],   x = q / N,                                 (`Hfunct_res`)
```
[…] gives an exact representation for the function `H_N(h, q)` to all orders in `h` in the large `N`
limit", and "It remains a challenge to prove this form rigorously".

**The reading stated here.** `log H_N(h, q)` is a formal power series in `h`. The coefficient of
every power of `h` in `N⁻² log H_N(h, q)` converges to that of `h² / 4 - P(x)` as `N → ∞` and
`q / N → x`, for `0 ≤ x < 1`. Nothing is said about the convergence at a fixed real `h ≠ 0`.
-/

open PowerSeries Filter

open scoped Nat Topology

namespace LGTComparator.OneLinkLargeN

/-- `1 / m!`, which is zero for a negative integer `m`. -/
noncomputable def inverseFactorial (m : ℤ) : ℝ := if 0 ≤ m then ((m.toNat)! : ℝ)⁻¹ else 0

/-- `A_N(κ) = det (1 / (κ_i + i - j)!)`, equation `ANqdet` of arXiv:2008.00773 with
`κ_i = k_i + q`. -/
noncomputable def A (N : ℕ) (κ : Fin N → ℕ) : ℝ :=
  (Matrix.of fun i j : Fin N ↦ inverseFactorial (κ i + (i : ℕ) - (j : ℕ))).det

/-- `B_N(r, q) = Σ_{k_1 + ⋯ + k_N = r} r! / (k_1! ⋯ k_N!) A_N(k + q) / A_N(q)`, equation `BNrs` of
arXiv:2008.00773. -/
noncomputable def B (N r q : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) r,
    (r ! : ℝ) / (∏ i, ((k i)! : ℝ)) * (A N (fun i ↦ k i + q) / A N fun _ ↦ q)

/-- `H_N(h, q)`, equation `Hfunct1` of arXiv:2008.00773, as a formal power series in `h`: the
coefficient of `h^{2r}` is `(N / 2)^{2r} B_N(r, q) / r!`. -/
noncomputable def H (N q : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then (N / 2 : ℝ) ^ n * B N (n / 2) q / (n / 2)! else 0

/-- `Ω(k, m)` of arXiv:2008.00773, the display after equation `Px_def`. -/
noncomputable def Omega (k m : ℕ) : ℝ :=
  4 ^ k * Real.Gamma (m / 2 + k + 1) * Real.Gamma (m + 2 * k) /
    (Real.Gamma (m / 2 + 1) * Real.Gamma m * Real.Gamma (k + 2) * Real.Gamma (2 * k + 2))

/-- The term of `P(x)` of order `x^m h^{2k + 2}`, without the factor `(h / 2)^{2k + 2}`. -/
noncomputable def termP (x : ℝ) (k m : ℕ) : ℝ := x ^ m * (-1) ^ (m + 1) * (Omega k m / (k + 1))

/-- `P(x) = Σ_{m ≥ 1} x^m (-1)^{m+1} Σ_{k ≥ 0} (h / 2)^{2k+2} Ω(k, m) / (k + 1)`, equation `Px_def`
of arXiv:2008.00773, as a formal power series in `h`: the coefficient of `h^{2k+2}` is
`2^{-(2k+2)} Σ_{m ≥ 1} x^m (-1)^{m+1} Ω(k, m) / (k + 1)`. -/
noncomputable def P (x : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n ∧ n ≠ 0 then
    (1 / 2) ^ n * ∑' m : ℕ, termP x (n / 2 - 1) (m + 1) else 0

/-- The sums over `m` in the definition of `P` converge for `|x| < 1`. -/
theorem summable_termP {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    Summable fun m : ℕ ↦ termP x k (m + 1) := by
  sorry

/-- **Equation `Hfunct_res` of arXiv:2008.00773, order by order in `h`.** If `N → ∞` and `q / N → x`
with `0 ≤ x < 1`, then for every `j` the coefficient of `h^j` in `N⁻² log H_N(h, q)` converges to
the coefficient of `h^j` in `h² / 4 - P(x)`. -/
theorem tendsto_coeff_log_H {N q : ℕ → ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hN : Tendsto N atTop atTop) (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun i ↦ coeff j (logOf (H (N i) (q i))) / (N i : ℝ) ^ 2) atTop
      (𝓝 (coeff j (C (1 / 4 : ℝ) * X ^ 2 - P x))) := by
  sorry

end LGTComparator.OneLinkLargeN
