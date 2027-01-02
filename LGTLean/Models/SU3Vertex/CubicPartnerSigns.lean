/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicCommutatorLimit
import LGTLean.Models.SU3Vertex.CubicCuts
import LGTLean.Net.CommutingPencil.Continuation

/-!
# The companion of the cubic matrix has positive off-diagonal entries

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

Let `y_j = p + j`, `p = (a + b - 3 n - c - d) / 6`, be the centred coordinates of the sites,
`K = s.K n` the diagonal matrix of the `y_j`, and `H(t) = s.H n t` the matrix `C` for these `ζ, ρ`
minus the constant term `s.scalar n t` of its diagonal as a polynomial in `y_j`. With
`u = w + 2 t + 3` (`s.ratioGap n t`) and `β = s.bias n` let
`J(t) = (1 + u)/2 • K H + (1 - u)/2 • H K + (u² - 1)/2 • K² + β • K` (`s.J n t`), called the
companion of `H`.

Let `V = V_n(t) = s.basis n 1 (s.rho n t)` be the matrix of the eigenvectors of `C`, in decreasing
order of the eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`, and let
`Y(t) = V⁻¹ J(t) V` be the matrix of the companion in this basis (`s.partner n t`).

Main result: for every `t ≥ 0` all off-diagonal entries of `Y(t)` are positive
(`Excess.partner_pos`).

The proof is by continuity in `z = 1 / (t + 1) ∈ [0, 1]`. The matrix
`M(z) = z³ (ρ(t) Y(t) - X(t)²)` of `CubicCommutatorLimit.lean`, where `X` is the diagonal matrix
of eigenvalues, extends continuously to `z = 0`, and has the same off-diagonal signs as `Y(t)`.
The double commutator of arXiv:2110.03521v1, equation (51b), becomes

  `d_{ij}(z) M_{ij} = 6 z³ (M²)_{ij}`   for `i ≠ j`,   with `d_{ij}(0) = (i - j)² - 1`.

At `z = 0` the off-diagonal entries of `M` are nonnegative, and `d_{ij}(0) > 0` wherever one of
them vanishes. For small `z` a negative minimum of the off-diagonal entries would contradict the
equation. For `z > 0` nonnegative off-diagonal entries are positive, since no proper set of
eigenvectors is invariant under the companion (`Excess.partner_pos_of_nonneg`). So the entries
cannot reach zero again.

## Main definitions

* `LGT.SU3Vertex.Excess.squareCoefficient` — the function `d_{ij}(z)`.

## Main results

* `LGT.SU3Vertex.Excess.square_equation` — the equation for `M`.
* `LGT.SU3Vertex.Excess.partner_pos` — positivity of the off-diagonal entries of `Y(t)` for all
  `t ≥ 0`.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (z : unitInterval)

/-- The coefficient of the companion in the double commutator for `t = 1/z - 1`, multiplied by
`z⁴`, as a polynomial in `z`. -/
def movingCoefficient : ℝ :=
  ((z : ℝ) ^ 2 * (s.linA n - s.linB n) + s.potential n 0 z) ^ 2 -
    (z : ℝ) ^ 2 * s.movingRatio n z ^ 2 / 2 -
    4 * (z : ℝ) ^ 4 * (s.edge n 0).C + 5 * (z : ℝ) ^ 4 / 4

/-- For `z ≠ 0` and `t = 1/z - 1` the function is `z⁴` times the coefficient `(s.edge n t).a` of
the companion. -/
theorem movingCoefficient_eq (hz : z ≠ 0) :
    s.movingCoefficient n z = (z : ℝ) ^ 4 * (s.edge n (magnitude z)).a := by
  rw [movingCoefficient, s.potential_base n z hz, s.movingRatio_eq n z hz, Sextic.a]
  simp only [edge]
  ring

/-- The coefficient `d_{ij}(z)` of `M_{ij}` in the equation `d_{ij}(z) M_{ij} = 6 z³ (M²)_{ij}`
for the off-diagonal entries of `M = s.movingPartner n z`. -/
def squareCoefficient (i j : Fin (n + 1)) : ℝ :=
  s.potential n 0 z * ((s.movingValue n 0 z i - s.movingValue n 0 z j) ^ 2 -
    s.movingCoefficient n z) -
  6 * (z : ℝ) ^ 2 * (s.movingValue n 0 z i ^ 2 + s.movingValue n 0 z j ^ 2)

theorem continuous_squareCoefficient (i j : Fin (n + 1)) :
    Continuous (fun z ↦ s.squareCoefficient n z i j) := by
  have hi := s.continuous_movingValue n 0 i
  have hj := s.continuous_movingValue n 0 j
  have hc : Continuous (s.movingCoefficient n) := by
    unfold movingCoefficient movingRatio potential
    fun_prop
  have hp := s.continuous_potential n 0
  unfold squareCoefficient
  fun_prop

/-- At `z = 0` the coefficient is `d_{ij}(0) = (i - j)² - 1`. -/
theorem squareCoefficient_zero (i j : Fin (n + 1)) :
    s.squareCoefficient n 0 i j = ((i.val : ℝ) - j.val) ^ 2 - 1 := by
  simp [squareCoefficient, movingCoefficient, movingValue_zero, potential_zero, grid]
  ring

/-- For `z ≠ 0` and `i ≠ j` the matrix `M = s.movingPartner n z` satisfies
`d_{ij}(z) M_{ij} = 6 z³ (M²)_{ij}`. -/
theorem square_equation (hz : z ≠ 0) (i j : Fin (n + 1)) (hij : i ≠ j) :
    s.squareCoefficient n z i j * s.movingPartner n z i j =
      6 * (z : ℝ) ^ 3 * (s.movingPartner n z * s.movingPartner n z) i j := by
  have he := (s.diagonal_pair n (magnitude_nonneg hz)).offDiag hij
  rw [squareCoefficient, s.potential_base n z hz, s.movingCoefficient_eq n z hz,
    s.movingValue_eq n 0 z le_rfl hz i, s.movingValue_eq n 0 z le_rfl hz j, add_zero,
    s.movingPartner_eq n z hz]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_apply,
    Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ hij, smul_eq_mul]
  linear_combination (z : ℝ) ^ 9 * (s.rho n (magnitude z)) ^ 2 * he

/-- For `z ≠ 0` all off-diagonal entries of `M = s.movingPartner n z` are positive. -/
theorem movingPartner_pos (hz : z ≠ 0) :
    ∀ i j, i ≠ j → 0 < s.movingPartner n z i j := by
  refine continue_square 0 (s.movingPartner n) (fun u ↦ 6 * (u : ℝ) ^ 3)
    (s.squareCoefficient n) (s.continuous_movingPartner n) (by fun_prop)
    (s.continuous_squareCoefficient n) (by simp) ?_ ?_ ?_ (s.square_equation n) z hz
  · intro i j hij
    obtain ⟨h, h'⟩ := s.movingPartner_initial n i j hij
    exact ⟨h, fun he ↦ by rw [s.squareCoefficient_zero]; exact sub_pos.mpr (h' he)⟩
  · intro u hu h i j hij
    have hc := mul_pos (pow_pos (parameter_pos hu) 3) (s.rho_pos n (magnitude_nonneg hu))
    rw [s.movingPartner_offDiag n u hu hij]
    apply mul_pos hc
    apply s.partner_pos_of_nonneg n (magnitude_nonneg hu) _ i j hij
    intro k l hkl
    have he := h k l hkl
    rw [s.movingPartner_offDiag n u hu hkl] at he
    exact nonneg_of_mul_nonneg_right he hc
  · intro u hu
    exact (mul_pos (by norm_num) (pow_pos (parameter_pos hu) 3)).le

/-- **Positivity of the companion.** For every real `t ≥ 0` all off-diagonal entries of
`Y = s.partner n t`, the companion in the ordered eigenbasis of the cubic matrix, are positive. -/
theorem partner_pos {t : ℝ} (ht : 0 ≤ t) (i j : Fin (n + 1)) (hij : i ≠ j) :
    0 < s.partner n t i j := by
  obtain ⟨u, hu, rfl⟩ := exists_parameter ht
  have he := s.movingPartner_pos n u hu i j hij
  rw [s.movingPartner_offDiag n u hu hij] at he
  exact pos_of_mul_pos_right he (mul_pos (pow_pos (parameter_pos hu) 3) (s.rho_pos n ht)).le

end LGT.SU3Vertex.Excess
