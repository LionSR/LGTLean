/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.LargeN

/-!
# The large-`N` form of the one-link integral of `SU(N)`: proof

The definitions and the statements repeat those of `Challenge.lean`; the proof is
`LGT.OneLink.tendsto_coeff_log_seriesH`.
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

theorem B_eq (N r q : ℕ) : B N r q = LGT.OneLink.coeffB N r q := rfl

theorem H_eq (N q : ℕ) : H N q = LGT.OneLink.seriesH N q := by
  ext n
  simp only [H, LGT.OneLink.seriesH, coeff_mk, B_eq, even_iff_two_dvd]
  split_ifs <;> ring

theorem P_eq (x : ℝ) : P x = LGT.OneLink.seriesP x := by
  ext n
  simp only [P, LGT.OneLink.seriesP, coeff_mk, even_iff_two_dvd]
  rfl

/-- The sums over `m` in the definition of `P` converge for `|x| < 1`. -/
theorem summable_termP {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    Summable fun m : ℕ ↦ termP x k (m + 1) := by
  exact LGT.OneLink.summable_seriesP hx k

/-- **Equation `Hfunct_res` of arXiv:2008.00773, order by order in `h`.** If `N → ∞` and `q / N → x`
with `0 ≤ x < 1`, then for every `j` the coefficient of `h^j` in `N⁻² log H_N(h, q)` converges to
the coefficient of `h^j` in `h² / 4 - P(x)`. -/
theorem tendsto_coeff_log_H {N q : ℕ → ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hN : Tendsto N atTop atTop) (hq : Tendsto (fun i ↦ (q i : ℝ) / N i) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun i ↦ coeff j (logOf (H (N i) (q i))) / (N i : ℝ) ^ 2) atTop
      (𝓝 (coeff j (C (1 / 4 : ℝ) * X ^ 2 - P x))) := by
  simp only [H_eq, P_eq]
  exact LGT.OneLink.tendsto_coeff_log_seriesH hx0 hx1 hN hq j

end LGTComparator.OneLinkLargeN
