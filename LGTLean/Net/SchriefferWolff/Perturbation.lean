/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.EffectiveHamiltonian
import LGTLean.Net.SchriefferWolff.Series

/-!
# The Schrieffer–Wolff expansion of the effective Hamiltonian, with error bounds

Let `H₀` and `V` be self-adjoint elements of a C*-algebra, for instance bounded self-adjoint
operators on a Hilbert space of any dimension, let the spectrum of `H₀` in `s` have distance at
least `Δ` from the rest, and let `p₀ = χ_s(H₀)`. Let `L` invert `[H₀, ·]` on block-off-diagonal
elements with `‖L X‖ ≤ κ ‖X‖`, `κ ≥ 1 / Δ`. For real `ε` with `5 κ ‖V‖ |ε| ≤ 1` let `P` be the
spectral projection of `H = H₀ + ε V` for the spectrum within `Δ / 2` of that of `H₀` in `s`.
Then:

* the generator `S` of the direct rotation from `P` to `p₀` is the sum of the series
  `Σ_n εⁿ S_n` of `LGTLean.Net.SchriefferWolff.Series`;
* `‖P - p₀‖ = sin ‖S‖ ≤ (5 / 2) κ |ε| ‖V‖`, for any position of the two parts of the spectrum;
* the effective Hamiltonian `H_eff = p₀ e^S H e^{-S} p₀` is
  `p₀ H₀ p₀ + ε p₀ V p₀ + Σ_{n ≥ 2} εⁿ H_{eff,n}`, and the error after the order `N ≥ 1` is at most
  `(5 / 8) ‖ε V‖ (5 κ ‖ε V‖)^N`.

The coefficients are given in closed form up to the order five.

For the part of the spectrum in an interval, or more generally if one part lies in a ball and the
other outside a larger concentric ball, `ManyBody.exists_isGapInverse` provides `L` with
`κ = 1 / Δ`: the condition is then `‖ε V‖ ≤ Δ / 5` and the error after the second order is at
most `(125 / 8) ‖ε V‖³ / Δ²`. For two parts in general position
`ManyBody.exists_isGapInverse_of_hasSpectralGap` provides `L` with `κ = 12 / (π Δ)`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 768–1090 (the section `sec:SW` and the perturbative expansion), in
finite dimension and for an interval. The source treats the series as formal and proves
convergence in `subs:convergence`; it states the remainder as `O(ε⁵)` (line 1083).

## Main definitions

* `ManyBody.SchriefferWolff.generatorCoeff` — `S_n`.
* `ManyBody.SchriefferWolff.effectiveCoeff` — `H_{eff,n}` for `n ≥ 2`.
* `ManyBody.SchriefferWolff.perturbedProj` — `P`.

## Main results

* `ManyBody.SchriefferWolff.generator_eq` — the generator of the direct rotation is the series.
* `ManyBody.SchriefferWolff.norm_perturbedProj_sub_le` — the bound of `‖P - p₀‖`.
* `ManyBody.SchriefferWolff.hasSum_effective`,
  `ManyBody.SchriefferWolff.norm_effective_sub_sum_le` — the expansion and its truncation error.
* `ManyBody.SchriefferWolff.effectiveCoeff_two` to
  `ManyBody.SchriefferWolff.effectiveCoeff_five`, `effectiveCoeff_three'`,
  `effectiveCoeff_four'`, `effectiveCoeff_four_of_scalar` — closed forms.
* `ManyBody.SchriefferWolff.effectiveCoeff_two_eq_neg_mul` — `H_{eff,2} = -p₀ V S_1 p₀` when `H₀`
  is a scalar on `p₀`.
-/

open Finset

namespace ManyBody

namespace SchriefferWolff

variable {A : Type*} [CStarAlgebra A]

/-- The coefficients `S_n` of the generator, for the perturbation `V`. Source: arXiv:1105.0675,
`Seq2`, line 966. -/
noncomputable def generatorCoeff (p₀ : A) (L : A →L[ℂ] A) (V : A) : ℕ → A :=
  ManyBody.generatorCoeff L (diag p₀ V) (offDiag p₀ V)

/-- **The coefficients `H_{eff,n}`** of the effective Hamiltonian for `n ≥ 2`,
`H_{eff,n} = Σ_k b_k p₀ (ad S)^k (V_od)_{n-1} p₀`. The values at `n = 0, 1` are zero; the terms
`p₀ H₀ p₀ + ε p₀ V p₀` are written separately, as in the source. Source: arXiv:1105.0675,
`Heff`, line 981. -/
noncomputable def effectiveCoeff (p₀ : A) (L : A →L[ℂ] A) (V : A) (n : ℕ) : A :=
  p₀ * transformedCoeff L (diag p₀ V) (offDiag p₀ V) (n - 1) * p₀

/-- The spectral projection of `H₀ + ε V` for the spectrum within `Δ / 2` of that of `H₀` in `s`.
Source: arXiv:1105.0675, line 789, with the correction of
`docs/paper-gaps/bdl11_interval_margins.tex`. -/
noncomputable def perturbedProj (H₀ V : A) (s : Set ℝ) (Δ ε : ℝ) : A :=
  spectralProj (nearSpectrum H₀ s (Δ / 2)) (H₀ + (ε : ℂ) • V)

/-! ### Closed forms -/

section Closed

variable {p₀ H₀ : A} {κ : ℝ} {L : A →L[ℂ] A} (V : A)

private theorem nestedLie_one {R : Type*} [Ring R] (S : ℕ → R) (X : R) (n : ℕ) :
    nestedLie S X 1 n = ⁅S n, X⁆ := by
  rw [nestedLie, sum_eq_single (n, 0)]
  · simp [nestedLie]
  · intro ij hij hne
    have h1 := mem_antidiagonal.mp hij
    have h2 : ij.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using h1) h)
    simp [nestedLie, h2, Ring.lie_def]
  · simp

theorem generatorCoeff_zero : generatorCoeff p₀ L V 0 = 0 :=
  ManyBody.generatorCoeff_zero _ _ _

/-- `S_1 = L V`. Source: arXiv:1105.0675, line 964. -/
theorem generatorCoeff_one (hL : IsGapInverse p₀ H₀ κ L) : generatorCoeff p₀ L V 1 = L V := by
  rw [generatorCoeff, ManyBody.generatorCoeff_succ, ManyBody.generatorCoeff_zero]
  simp [cothCoeff_zero, nestedLie, Ring.lie_def, hL.apply_offDiag]

/-- `S_2 = -L [V_d, S_1]`. Source: arXiv:1105.0675, line 965. -/
theorem generatorCoeff_two :
    generatorCoeff p₀ L V 2 = -L ⁅diag p₀ V, generatorCoeff p₀ L V 1⁆ := by
  rw [generatorCoeff, ManyBody.generatorCoeff_succ]
  simp [sum_range_succ, cothCoeff_zero, cothCoeff_one, nestedLie]

private theorem nestedLie_two_two (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S X 2 2 = ⁅S 1, ⁅S 1, X⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, nestedLie_one, h0, Ring.lie_def]

private theorem nestedLie_two_three (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S X 2 3 = ⁅S 1, ⁅S 2, X⁆⁆ + ⁅S 2, ⁅S 1, X⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero, nestedLie_one, h0, Ring.lie_def]
  noncomm_ring

private theorem nestedLie_two_one (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S X 2 1 = 0 :=
  nestedLie_eq_zero h0 X (by norm_num)

private theorem nestedLie_three_three (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S X 3 3 = ⁅S 1, ⁅S 1, ⁅S 1, X⁆⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, nestedLie_two_two S h0, nestedLie_two_one S h0,
    nestedLie_eq_zero h0 X (show 0 < 2 by norm_num), h0, Ring.lie_def]

private theorem nestedLie_three_four (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S X 3 4 = ⁅S 1, ⁅S 1, ⁅S 2, X⁆⁆⁆ + ⁅S 1, ⁅S 2, ⁅S 1, X⁆⁆⁆ +
      ⁅S 2, ⁅S 1, ⁅S 1, X⁆⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero, nestedLie_two_two S h0, nestedLie_two_one S h0,
    nestedLie_two_three S h0, nestedLie_eq_zero h0 X (show 0 < 2 by norm_num), h0,
    Ring.lie_def]
  noncomm_ring

/-- `S_3 = -L [V_d, S_2] + (1 / 3) L [S_1, [S_1, V_od]]`. Source: arXiv:1105.0675, line 1000. -/
theorem generatorCoeff_three :
    generatorCoeff p₀ L V 3 = -L ⁅diag p₀ V, generatorCoeff p₀ L V 2⁆ + (1 / 3 : ℂ) •
      L ⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆ := by
  have h0 : generatorCoeff p₀ L V 0 = 0 := generatorCoeff_zero V
  refine (ManyBody.generatorCoeff_succ _ _ _ _).trans ?_
  change L (-⁅diag p₀ V, generatorCoeff p₀ L V 2⁆ + ∑ k ∈ range 3, (cothCoeff k : ℂ) •
    nestedLie (generatorCoeff p₀ L V) (offDiag p₀ V) k 2) = _
  simp only [sum_range_succ, sum_range_zero, nestedLie_two_two _ h0, cothCoeff_one,
    cothCoeff_two]
  simp [nestedLie]

/-- `S_4 = -L [V_d, S_3] + (1 / 3) L ([S_1, [S_2, V_od]] + [S_2, [S_1, V_od]])`. Source:
arXiv:1105.0675, line 1001. -/
theorem generatorCoeff_four :
    generatorCoeff p₀ L V 4 = -L ⁅diag p₀ V, generatorCoeff p₀ L V 3⁆ + (1 / 3 : ℂ) •
      L (⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 2, offDiag p₀ V⁆⁆ +
        ⁅generatorCoeff p₀ L V 2, ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆) := by
  have h0 : generatorCoeff p₀ L V 0 = 0 := generatorCoeff_zero V
  refine (ManyBody.generatorCoeff_succ _ _ _ _).trans ?_
  change L (-⁅diag p₀ V, generatorCoeff p₀ L V 3⁆ + ∑ k ∈ range 4, (cothCoeff k : ℂ) •
    nestedLie (generatorCoeff p₀ L V) (offDiag p₀ V) k 3) = _
  simp only [sum_range_succ, sum_range_zero, nestedLie_two_three _ h0, cothCoeff_one,
    cothCoeff_two, cothCoeff_three]
  simp [nestedLie]

theorem effectiveCoeff_one : effectiveCoeff p₀ L V 1 = 0 := by
  simp [effectiveCoeff, transformedCoeff, tanhCoeff_zero]

/-- **Second order**, `H_{eff,2} = (1 / 2) p₀ [S_1, V_od] p₀`. Source: arXiv:1105.0675, `H1`,
line 1003. -/
theorem effectiveCoeff_two : effectiveCoeff p₀ L V 2 =
    (1 / 2 : ℂ) • (p₀ * ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆ * p₀) := by
  rw [effectiveCoeff, transformedCoeff]
  simp only [Nat.add_one_sub_one, sum_range_succ, sum_range_zero, nestedLie_one, tanhCoeff_zero,
    tanhCoeff_one]
  simp [generatorCoeff]

/-- **Third order**, `H_{eff,3} = (1 / 2) p₀ [S_2, V_od] p₀`. Source: arXiv:1105.0675, `H2`,
line 1004. -/
theorem effectiveCoeff_three : effectiveCoeff p₀ L V 3 =
    (1 / 2 : ℂ) • (p₀ * ⁅generatorCoeff p₀ L V 2, offDiag p₀ V⁆ * p₀) := by
  rw [effectiveCoeff, transformedCoeff]
  simp only [Nat.add_one_sub_one, sum_range_succ, sum_range_zero, nestedLie_one, tanhCoeff_zero,
    tanhCoeff_one, tanhCoeff_two]
  simp [generatorCoeff]

/-- **Fourth order**,
`H_{eff,4} = (1 / 2) p₀ [S_3, V_od] p₀ - (1 / 24) p₀ [S_1, [S_1, [S_1, V_od]]] p₀`. Source:
arXiv:1105.0675, `H3`, line 1005. -/
theorem effectiveCoeff_four : effectiveCoeff p₀ L V 4 =
    (1 / 2 : ℂ) • (p₀ * ⁅generatorCoeff p₀ L V 3, offDiag p₀ V⁆ * p₀) -
      (1 / 24 : ℂ) • (p₀ * ⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 1,
        ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆⁆ * p₀) := by
  have h0 : ManyBody.generatorCoeff L (diag p₀ V) (offDiag p₀ V) 0 = 0 := generatorCoeff_zero V
  rw [effectiveCoeff, transformedCoeff]
  simp only [Nat.add_one_sub_one, sum_range_succ, sum_range_zero, nestedLie_one, tanhCoeff_zero,
    tanhCoeff_one, tanhCoeff_two, tanhCoeff_three, nestedLie_three_three _ h0]
  simp [generatorCoeff, mul_add, add_mul, sub_eq_add_neg, neg_div]

/-- **Fifth order**, `H_{eff,5} = (1 / 2) p₀ [S_4, V_od] p₀ - (1 / 24) p₀ X p₀`, with `X` the sum
of the three orderings of `S_1, S_1, S_2` in the threefold commutator. Source: arXiv:1105.0675,
`H4`, line 1006. -/
theorem effectiveCoeff_five : effectiveCoeff p₀ L V 5 =
    (1 / 2 : ℂ) • (p₀ * ⁅generatorCoeff p₀ L V 4, offDiag p₀ V⁆ * p₀) -
      (1 / 24 : ℂ) • (p₀ *
        (⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 1,
            ⁅generatorCoeff p₀ L V 2, offDiag p₀ V⁆⁆⁆ +
          ⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 2,
            ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆⁆ +
          ⁅generatorCoeff p₀ L V 2, ⁅generatorCoeff p₀ L V 1,
            ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆⁆) * p₀) := by
  have h0 : ManyBody.generatorCoeff L (diag p₀ V) (offDiag p₀ V) 0 = 0 := generatorCoeff_zero V
  have h4 : tanhCoeff 4 = 0 := by simp [tanhCoeff, show ¬ Odd 4 by decide]
  rw [effectiveCoeff, transformedCoeff]
  simp only [Nat.add_one_sub_one, sum_range_succ, sum_range_zero, nestedLie_one, tanhCoeff_zero,
    tanhCoeff_one, tanhCoeff_two, tanhCoeff_three, h4, nestedLie_three_four _ h0]
  simp [generatorCoeff, mul_add, add_mul, sub_eq_add_neg, neg_div]
  abel

private theorem lie_neg' (x y : A) : ⁅-x, y⁆ = ⁅y, x⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- The third order in terms of `S_1`: `H_{eff,3} = (1 / 2) p₀ [V_od, L [V_d, S_1]] p₀`. Source:
arXiv:1105.0675, `Heff3`, line 1012. -/
theorem effectiveCoeff_three' (hL : IsGapInverse p₀ H₀ κ L) : effectiveCoeff p₀ L V 3 =
    (1 / 2 : ℂ) • (p₀ * ⁅offDiag p₀ V, L ⁅diag p₀ V, L V⁆⁆ * p₀) := by
  rw [effectiveCoeff_three, generatorCoeff_two, generatorCoeff_one V hL, lie_neg']

/-- The fourth order in terms of `S_1`:
`H_{eff,4} = p₀ (-(1 / 2) [V_od, L [V_d, L [V_d, S_1]]] - (1 / 6) [V_od, L [S_1, [S_1, V_od]]]
- (1 / 24) [S_1, [S_1, [S_1, V_od]]]) p₀`. Source: arXiv:1105.0675, `Heff4`, line 1022, with the
values of the coefficients inserted (line 1080). -/
theorem effectiveCoeff_four' (hL : IsGapInverse p₀ H₀ κ L) : effectiveCoeff p₀ L V 4 =
    -((1 / 2 : ℂ) • (p₀ * ⁅offDiag p₀ V, L ⁅diag p₀ V, L ⁅diag p₀ V, L V⁆⁆⁆ * p₀) +
      (1 / 6 : ℂ) • (p₀ * ⁅offDiag p₀ V, L ⁅L V, ⁅L V, offDiag p₀ V⁆⁆⁆ * p₀) +
      (1 / 24 : ℂ) • (p₀ * ⁅L V, ⁅L V, ⁅L V, offDiag p₀ V⁆⁆⁆ * p₀)) := by
  have h1 : ∀ x y z : A, ⁅-x + (1 / 3 : ℂ) • y, z⁆ = ⁅z, x⁆ - (1 / 3 : ℂ) • ⁅z, y⁆ := by
    intro x y z
    simp only [Ring.lie_def, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      smul_sub]
    abel
  have h2 : ∀ x : A, L ⁅diag p₀ V, -x⁆ = -L ⁅diag p₀ V, x⁆ := by
    intro x
    rw [← map_neg]
    congr 1
    simp only [Ring.lie_def]
    noncomm_ring
  have h3 : ∀ x y : A, ⁅x, -y⁆ = -⁅x, y⁆ := by
    intro x y
    simp only [Ring.lie_def]
    noncomm_ring
  rw [effectiveCoeff_four, generatorCoeff_three, generatorCoeff_two, generatorCoeff_one V hL, h1,
    h2, h3]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_neg,
    neg_mul, smul_neg]
  norm_num
  abel

variable {V} {t : ℂ} (hp : IsIdempotentElem p₀) (hL : IsGapInverse p₀ H₀ κ L)
  (hc : Commute p₀ H₀) (ht : H₀ * p₀ = t • p₀)
include hL hc ht

/-- **Moving the energy denominator** when `H₀` is a scalar on `p₀`:
`p₀ L(X) 𝒪(Y) p₀ = -p₀ 𝒪(X) L(Y) p₀`. -/
theorem mul_apply_mul_offDiag (X Y : A) :
    p₀ * L X * offDiag p₀ Y * p₀ = -(p₀ * offDiag p₀ X * L Y * p₀) := by
  have ht' : p₀ * H₀ = t • p₀ := hc.eq.trans ht
  rw [← hL.lie_apply Y, ← hL.lie_apply X, Ring.lie_def, Ring.lie_def]
  have h1 : p₀ * L X * (H₀ * L Y - L Y * H₀) * p₀ =
      p₀ * L X * H₀ * L Y * p₀ - p₀ * L X * L Y * (H₀ * p₀) := by noncomm_ring
  have h2 : p₀ * (H₀ * L X - L X * H₀) * L Y * p₀ =
      p₀ * H₀ * L X * L Y * p₀ - p₀ * L X * H₀ * L Y * p₀ := by noncomm_ring
  rw [h1, h2, ht, ht']
  simp only [mul_smul_comm, smul_mul_assoc]
  abel

/-- The identity `p₀ [L(X), 𝒪(Y)] p₀ = -p₀ [𝒪(X), L(Y)] p₀` when `H₀` is a scalar on `p₀`.
Source: arXiv:1105.0675, `nice_ident`, line 1054. -/
theorem mul_lie_apply_offDiag_mul (X Y : A) :
    p₀ * ⁅L X, offDiag p₀ Y⁆ * p₀ = -(p₀ * ⁅offDiag p₀ X, L Y⁆ * p₀) := by
  have h1 := mul_apply_mul_offDiag hL hc ht X Y
  have h2 := mul_apply_mul_offDiag hL hc ht Y X
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc]
  rw [h1, h2]
  abel

include hp in
/-- **The second order for a scalar low-energy part**, `H_{eff,2} = -p₀ V S_1 p₀`. -/
theorem effectiveCoeff_two_eq_neg_mul : effectiveCoeff p₀ L V 2 = -(p₀ * V * L V * p₀) := by
  have h1 := mul_apply_mul_offDiag hL hc ht V V
  have h2 : p₀ * offDiag p₀ V * L V * p₀ = p₀ * V * L V * p₀ := by
    have h3 : V - offDiag p₀ V = diag p₀ V :=
      sub_eq_of_eq_add (diag_add_offDiag p₀ V).symm
    have h4 : p₀ * diag p₀ V * L V * p₀ = 0 := by
      have h5 := ((hL.isOffDiag V).mul_of_commute_left (commute_diag hp V))
      rw [mul_assoc p₀]
      exact ((isOffDiag_iff hp).mp h5).1
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← sub_mul, ← sub_mul, ← mul_sub, h3, h4]
  have h3 : p₀ * ⁅L V, offDiag p₀ V⁆ * p₀ = -(2 : ℂ) • (p₀ * V * L V * p₀) := by
    simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc]
    rw [h1, h2, neg_smul, two_smul]
    abel
  rw [effectiveCoeff_two, generatorCoeff_one V hL, h3, smul_smul]
  norm_num

include hp in
/-- **The fourth order for a scalar low-energy part**,
`H_{eff,4} = p₀ ((1 / 8) [S_1, [S_1, [S_1, V_od]]] - (1 / 2) [V_od, L [V_d, L [V_d, S_1]]]) p₀`.
Source: arXiv:1105.0675, `Heff4simple`, line 1061. -/
theorem effectiveCoeff_four_of_scalar : effectiveCoeff p₀ L V 4 =
    (1 / 8 : ℂ) • (p₀ * ⁅L V, ⁅L V, ⁅L V, offDiag p₀ V⁆⁆⁆ * p₀) -
      (1 / 2 : ℂ) • (p₀ * ⁅offDiag p₀ V, L ⁅diag p₀ V, L ⁅diag p₀ V, L V⁆⁆⁆ * p₀) := by
  have h1 : IsOffDiag p₀ ⁅L V, ⁅L V, offDiag p₀ V⁆⁆ :=
    (hL.isOffDiag V).lie ((hL.isOffDiag V).commute_lie (isOffDiag_offDiag hp V))
  have h2 := mul_lie_apply_offDiag_mul hL hc ht V ⁅L V, ⁅L V, offDiag p₀ V⁆⁆
  rw [h1.offDiag_eq hp] at h2
  rw [effectiveCoeff_four' V hL, h2]
  module

end Closed

/-! ### The expansion -/

section Expansion

variable {H₀ V : A} {s : Set ℝ} {Δ κ ε : ℝ} {L : A →L[ℂ] A}

private theorem star_generatorCoeff {p₀ : A} (hp : IsSelfAdjoint p₀) (hH : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (hL : IsGapInverse p₀ H₀ κ L) (n : ℕ) :
    star (generatorCoeff p₀ L V n) = -generatorCoeff p₀ L V n := by
  have hD : star (diag p₀ V) = diag p₀ V := by rw [star_diag hp, hV.star_eq]
  have hW : star (offDiag p₀ V) = offDiag p₀ V := by rw [star_offDiag hp, hV.star_eq]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [generatorCoeff_zero, star_zero, neg_zero]
    | succ n =>
      have hN : ∀ k m, m ≤ n → star (nestedLie (generatorCoeff p₀ L V) (offDiag p₀ V) k m) =
          nestedLie (generatorCoeff p₀ L V) (offDiag p₀ V) k m := by
        intro k
        induction k with
        | zero =>
          intro m _
          rw [nestedLie]
          split_ifs
          exacts [hW, star_zero A]
        | succ k ihk =>
          intro m hm
          rw [nestedLie, star_sum]
          refine sum_congr rfl fun ij hij ↦ ?_
          have h1 := mem_antidiagonal.mp hij
          rw [Ring.lie_def, star_sub, star_mul, star_mul, ihk _ (by omega), ih _ (by omega)]
          noncomm_ring
      have h1 : generatorCoeff p₀ L V (n + 1) = L (-⁅diag p₀ V, generatorCoeff p₀ L V n⁆ +
          ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
            nestedLie (generatorCoeff p₀ L V) (offDiag p₀ V) k n) :=
        ManyBody.generatorCoeff_succ _ _ _ _
      have h2 : ∀ X : A, star X = X → star (L X) = -L X := fun X hX ↦ by
        have h3 := hL.apply_star hp hH X
        rw [hX] at h3
        exact eq_neg_of_add_eq_zero_left (by nth_rw 2 [h3]; exact add_neg_cancel _)
      rw [h1]
      refine h2 _ ?_
      rw [star_add, star_neg, star_sum]
      congr 1
      · rw [Ring.lie_def, star_sub, star_mul, star_mul, hD, ih n (Nat.lt_succ_self n)]
        noncomm_ring
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [star_smul, hN k n le_rfl, Complex.star_def, Complex.conj_ofReal]

variable (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hs : HasSpectralGap H₀ s Δ) (hΔ : 0 < Δ)
  (hL : IsGapInverse (spectralProj s H₀) H₀ κ L) (hκ : Δ⁻¹ ≤ κ) (hε : 5 * κ * ‖V‖ * |ε| ≤ 1)

/-- The sum of the series of the generator. -/
noncomputable def generatorSum (p₀ : A) (L : A →L[ℂ] A) (V : A) (ε : ℝ) : A :=
  generatorSeries L (diag p₀ V) (offDiag p₀ V) ε

include hs hΔ hL hκ hε

omit hL in
private theorem setup : 0 ≤ κ ∧ ‖diag (spectralProj s H₀) V‖ ≤ ‖V‖ ∧
    ‖offDiag (spectralProj s H₀) V‖ ≤ ‖V‖ ∧ 5 * κ * ‖V‖ * ‖(ε : ℂ)‖ ≤ 1 := by
  have hp := isStarProjection_spectralProj hs hΔ
  exact ⟨(inv_pos.mpr hΔ).le.trans hκ, norm_diag_le hp V, norm_offDiag_le hp V,
    by rwa [Complex.norm_real, Real.norm_eq_abs]⟩

omit hs hL in
/-- The condition implies `‖ε V‖ ≤ Δ / 5`. -/
private theorem five_mul_le : 5 * (|ε| * ‖V‖) ≤ Δ := by
  have h1 : Δ⁻¹ * (5 * (|ε| * ‖V‖)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hκ (by positivity)).trans (by linarith)
  rwa [inv_mul_le_iff₀ hΔ, mul_one] at h1

omit hκ hε hΔ hs in
/-- The generator commutes with the grading: it is block-off-diagonal. -/
private theorem coeff_offDiag (n : ℕ) :
    IsOffDiag (spectralProj s H₀) (generatorCoeff (spectralProj s H₀) L V n) :=
  isOffDiag_generatorCoeff hL n

/-- `‖S‖ ≤ (5 / 2) κ |ε| ‖V‖ ≤ 1 / 2`. -/
theorem norm_generatorSum_le :
    ‖generatorSum (spectralProj s H₀) L V ε‖ ≤ 5 / 2 * κ * ‖V‖ * |ε| := by
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have := norm_generatorSeries_le h1 hL h2 h3 h4
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- **Truncation of the generator**: the error after the order `N` is at most
`(5 κ ‖ε V‖)^{N+1} / 2`. -/
theorem norm_generatorSum_sub_sum_le (N : ℕ) :
    ‖generatorSum (spectralProj s H₀) L V ε -
        ∑ n ∈ range (N + 1), (ε : ℂ) ^ n • generatorCoeff (spectralProj s H₀) L V n‖ ≤
      (5 * κ * ‖V‖ * |ε|) ^ (N + 1) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have := norm_generatorSeries_sub_sum_le h1 hL h2 h3 h4 N
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- The transformed Hamiltonian. Source: arXiv:1105.0675, `transformed1`, line 921. -/
theorem exp_generatorSum_conj :
    NormedSpace.exp (generatorSum (spectralProj s H₀) L V ε) * (H₀ + (ε : ℂ) • V) *
        NormedSpace.exp (-generatorSum (spectralProj s H₀) L V ε) =
      H₀ + (ε : ℂ) • diag (spectralProj s H₀) V + (ε : ℂ) • evalSeries tanhSeries
        (adMap (generatorSum (spectralProj s H₀) L V ε)) (offDiag (spectralProj s H₀) V) := by
  have hp := (isStarProjection_spectralProj hs hΔ).isIdempotentElem
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have h := exp_generatorSeries_conj h1 hL h2 h3 h4 hp (commute_diag hp V)
    (isOffDiag_offDiag hp V)
  rwa [diag_add_offDiag] at h

include hH hV

/-- The generator is antihermitian. Source: arXiv:1105.0675, `Sseries`, line 953. -/
theorem star_generatorSum : star (generatorSum (spectralProj s H₀) L V ε) =
    -generatorSum (spectralProj s H₀) L V ε := by
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have h := (summable_generatorSeries h1 hL h2 h3 h4).of_norm.hasSum
  refine h.star.unique (h.neg.congr_fun fun n ↦ ?_)
  have h5 := star_generatorCoeff (isStarProjection_spectralProj hs hΔ).isSelfAdjoint hH hV hL n
  rw [generatorCoeff] at h5
  rw [star_smul, h5, star_pow, Complex.star_def, Complex.conj_ofReal, smul_neg]

/-- **`e^S` rotates the perturbed spectral projection into the unperturbed one**,
`e^S P e^{-S} = p₀`. -/
theorem exp_generatorSum_conj_perturbedProj :
    NormedSpace.exp (generatorSum (spectralProj s H₀) L V ε) * perturbedProj H₀ V s Δ ε *
      NormedSpace.exp (-generatorSum (spectralProj s H₀) L V ε) = spectralProj s H₀ := by
  have hp := isStarProjection_spectralProj hs hΔ
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have h5 := five_mul_le hΔ hκ hε
  have hS := star_generatorSum hH hV hs hΔ hL hκ hε
  have hconj := exp_generatorSum_conj hs hΔ hL hκ hε
  have hb : IsSelfAdjoint (H₀ + (ε : ℂ) • V) := by
    refine hH.add ?_
    rw [IsSelfAdjoint, star_smul, hV.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hbn : ‖H₀ + (ε : ℂ) • V - H₀‖ = |ε| * ‖V‖ := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have htn := norm_transformed_le h1 hL h2 h3 h4
  have htc := commute_transformed h1 hL h2 h3 h4 (isOffDiag_offDiag hp.isIdempotentElem V)
  rw [generatorSum] at *
  set S := generatorSeries L (diag (spectralProj s H₀) V) (offDiag (spectralProj s H₀) V) ε
  set T := H₀ + (ε : ℂ) • diag (spectralProj s H₀) V + (ε : ℂ) • evalSeries tanhSeries
    (adMap S) (offDiag (spectralProj s H₀) V)
  have hT : IsSelfAdjoint T := by
    rw [← hconj, ← DirectRotation.star_exp hS]
    exact hb.conjugate _
  have hTn : ‖T - H₀‖ ≤ 13 / 8 * (|ε| * ‖V‖) := by
    have h6 : T - H₀ = (ε : ℂ) • diag (spectralProj s H₀) V + (ε : ℂ) • evalSeries tanhSeries
        (adMap S) (offDiag (spectralProj s H₀) V) := by
      simp only [T]
      abel
    rw [Complex.norm_real, Real.norm_eq_abs] at htn
    have h7 : ‖(ε : ℂ) • diag (spectralProj s H₀) V‖ ≤ |ε| * ‖V‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    rw [h6]
    exact (norm_add_le _ _).trans (by linarith)
  have hTc : Commute (spectralProj s H₀) T :=
    ((commute_spectralProj s H₀).add_right
      ((commute_diag hp.isIdempotentElem V).smul_right _)).add_right (htc.smul_right _)
  have h6 := spectralProj_eq_of_commute hH hT hs hTc (δ := Δ / 2) (by linarith) (by linarith)
  have hg1 : HasSpectralGap (H₀ + (ε : ℂ) • V) (nearSpectrum H₀ s (Δ / 2)) (Δ / 4) :=
    (hs.of_norm_sub_le hH (by linarith) (by linarith)).mono (by linarith)
  have hg2 : HasSpectralGap T (nearSpectrum H₀ s (Δ / 2)) (Δ / 4) :=
    (hs.of_norm_sub_le hH (by linarith) (by linarith)).mono (by linarith)
  rw [perturbedProj, ← h6]
  refine spectralProj_conj hb hT (DirectRotation.exp_mul_exp_neg S) ?_ hg1 hg2 (by linarith)
  rw [← hconj, mul_assoc _ (NormedSpace.exp (-S)), DirectRotation.exp_neg_mul_exp, mul_one]

omit hV hL in
theorem isStarProjection_perturbedProj : IsStarProjection (perturbedProj H₀ V s Δ ε) := by
  have h5 := five_mul_le hΔ hκ hε
  have hbn : ‖H₀ + (ε : ℂ) • V - H₀‖ = |ε| * ‖V‖ := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact isStarProjection_spectralProj
    ((hs.of_norm_sub_le hH (δ := Δ / 2) (by linarith) (by linarith)).mono
      (by linarith : Δ / 4 ≤ _)) (by linarith)

/-- **The series is the generator of the direct rotation** from the perturbed spectral projection
to the unperturbed one. Source: arXiv:1105.0675, lines 895–900 and 948–985. -/
theorem generator_eq : DirectRotation.generator (spectralProj s H₀) (perturbedProj H₀ V s Δ ε) =
    generatorSum (spectralProj s H₀) L V ε := by
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  refine (DirectRotation.eq_generator (isStarProjection_spectralProj hs hΔ)
    (isStarProjection_perturbedProj hH hs hΔ hκ hε)
    (star_generatorSum hH hV hs hΔ hL hκ hε)
    (isOffDiag_generatorSeries h1 hL h2 h3 h4)
    (exp_generatorSum_conj_perturbedProj hH hV hs hΔ hL hκ hε) ?_).symm
  have h5 := norm_generatorSum_le hs hΔ hL hκ hε
  have h6 := Real.pi_gt_three
  linarith

/-- **The perturbation of the spectral projection** for any position of the two parts of the
spectrum: `‖P - p₀‖ ≤ (5 / 2) κ |ε| ‖V‖ ≤ 1 / 2`. -/
theorem norm_perturbedProj_sub_le :
    ‖perturbedProj H₀ V s Δ ε - spectralProj s H₀‖ ≤ 5 / 2 * κ * ‖V‖ * |ε| := by
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have h5 := norm_generatorSum_le hs hΔ hL hκ hε
  have h6 := Real.pi_gt_three
  rw [DirectRotation.norm_sub_eq_sin (isStarProjection_spectralProj hs hΔ)
    (star_generatorSum hH hV hs hΔ hL hκ hε) (isOffDiag_generatorSeries h1 hL h2 h3 h4)
    (exp_generatorSum_conj_perturbedProj hH hV hs hΔ hL hκ hε) (by linarith)]
  exact (Real.sin_le (norm_nonneg _)).trans h5

theorem norm_perturbedProj_sub_lt_one :
    ‖perturbedProj H₀ V s Δ ε - spectralProj s H₀‖ < 1 :=
  (norm_perturbedProj_sub_le hH hV hs hΔ hL hκ hε).trans_lt (by linarith)

private theorem effective_eq_transformed :
    DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
        (H₀ + (ε : ℂ) • V) =
      spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀) +
        spectralProj s H₀ * ((ε : ℂ) • evalSeries tanhSeries
          (adMap (generatorSum (spectralProj s H₀) L V ε)) (offDiag (spectralProj s H₀) V)) *
            spectralProj s H₀ := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hpp : spectralProj s H₀ * spectralProj s H₀ = spectralProj s H₀ := hp.isIdempotentElem
  have h1 : spectralProj s H₀ * diag (spectralProj s H₀) V * spectralProj s H₀ =
      spectralProj s H₀ * V * spectralProj s H₀ := by
    have h2 := ((isOffDiag_iff hp.isIdempotentElem).mp
      (isOffDiag_offDiag hp.isIdempotentElem V)).1
    conv_rhs => rw [← diag_add_offDiag (spectralProj s H₀) V]
    rw [mul_add, add_mul, h2, add_zero]
  rw [DirectRotation.effective, DirectRotation.star_rotation, DirectRotation.rotation,
    generator_eq hH hV hs hΔ hL hκ hε, exp_generatorSum_conj hs hΔ hL hκ hε, mul_add, mul_add,
    add_mul, add_mul, mul_smul_comm, smul_mul_assoc, h1, mul_assoc _ H₀,
    ← (commute_spectralProj s H₀).eq, ← mul_assoc, hpp]

/-- **The expansion of the effective Hamiltonian**,
`H_eff = p₀ H₀ + ε p₀ V p₀ + Σ_n εⁿ H_{eff,n}`, absolutely convergent for `5 κ ‖V‖ |ε| ≤ 1`.
Source: arXiv:1105.0675, `Heff`, line 981. -/
theorem hasSum_effective :
    HasSum (fun n ↦ (ε : ℂ) ^ n • effectiveCoeff (spectralProj s H₀) L V n)
      (DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
          (H₀ + (ε : ℂ) • V) -
        (spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀))) := by
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have h := (((hasSum_transformedCoeff h1 hL h2 h3 h4).const_smul (ε : ℂ)).mul_left
    (spectralProj s H₀)).mul_right (spectralProj s H₀)
  rw [effective_eq_transformed hH hV hs hΔ hL hκ hε, add_sub_cancel_left]
  rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
  have h5 : effectiveCoeff (spectralProj s H₀) L V 0 = 0 := effectiveCoeff_one V
  rw [h5, smul_zero, sub_zero]
  refine h.congr_fun fun n ↦ ?_
  rw [effectiveCoeff, Nat.add_sub_cancel, smul_smul, ← pow_succ', mul_smul_comm, smul_mul_assoc]

/-- **The truncation error of the effective Hamiltonian**: after the order `N + 1` it is at most
`(5 / 8) ‖ε V‖ (5 κ ‖ε V‖)^{N+1}`, for every `N`. The source has `O(ε⁵)` after the fourth order,
arXiv:1105.0675, line 1083. -/
theorem norm_effective_sub_sum_le (N : ℕ) :
    ‖DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
          (H₀ + (ε : ℂ) • V) -
        (spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀) +
          ∑ n ∈ range (N + 2), (ε : ℂ) ^ n • effectiveCoeff (spectralProj s H₀) L V n)‖ ≤
      5 / 8 * (|ε| * ‖V‖) * (5 * κ * ‖V‖ * |ε|) ^ (N + 1) := by
  have hp := isStarProjection_spectralProj hs hΔ
  obtain ⟨h1, h2, h3, h4⟩ := setup hs hΔ hκ hε
  have h := norm_transformed_sub_sum_le h1 hL h2 h3 h4 N
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  refine le_trans ?_ h
  have h5 : effectiveCoeff (spectralProj s H₀) L V 0 = 0 := effectiveCoeff_one V
  rw [effective_eq_transformed hH hV hs hΔ hL hκ hε, add_sub_add_left_eq_sub, sum_range_succ', h5,
    smul_zero, add_zero]
  have h6 : ∀ X : A, ‖spectralProj s H₀ * X * spectralProj s H₀‖ ≤ ‖X‖ := fun X ↦
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp.norm_le)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le))
  refine le_trans (le_of_eq ?_) (h6 _)
  rw [mul_sub, sub_mul, mul_sum, sum_mul]
  congr 2
  refine sum_congr rfl fun n _ ↦ ?_
  rw [effectiveCoeff, Nat.add_sub_cancel, mul_smul_comm, smul_mul_assoc]

/-- **Second order with error bound**:
`‖H_eff - p₀ H₀ - ε p₀ V p₀ - ε² H_{eff,2}‖ ≤ (125 / 8) κ² ‖ε V‖³`. -/
theorem norm_effective_sub_second_order_le :
    ‖DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
          (H₀ + (ε : ℂ) • V) -
        (spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀) +
          (ε : ℂ) ^ 2 • effectiveCoeff (spectralProj s H₀) L V 2)‖ ≤
      125 / 8 * κ ^ 2 * (|ε| * ‖V‖) ^ 3 := by
  have h := norm_effective_sub_sum_le hH hV hs hΔ hL hκ hε 1
  have h5 : effectiveCoeff (spectralProj s H₀) L V 0 = 0 := effectiveCoeff_one V
  simp only [sum_range_succ, sum_range_zero, h5, effectiveCoeff_one, smul_zero, zero_add] at h
  exact h.trans_eq (by ring)

/-- **Fourth order with error bound**: the error after the terms of the orders two, three and four
is at most `(3125 / 8) κ⁴ ‖ε V‖⁵`. -/
theorem norm_effective_sub_fourth_order_le :
    ‖DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
          (H₀ + (ε : ℂ) • V) -
        (spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀) +
          ((ε : ℂ) ^ 2 • effectiveCoeff (spectralProj s H₀) L V 2 +
            (ε : ℂ) ^ 3 • effectiveCoeff (spectralProj s H₀) L V 3 +
            (ε : ℂ) ^ 4 • effectiveCoeff (spectralProj s H₀) L V 4))‖ ≤
      3125 / 8 * κ ^ 4 * (|ε| * ‖V‖) ^ 5 := by
  have h := norm_effective_sub_sum_le hH hV hs hΔ hL hκ hε 3
  have h5 : effectiveCoeff (spectralProj s H₀) L V 0 = 0 := effectiveCoeff_one V
  simp only [sum_range_succ, sum_range_zero, h5, effectiveCoeff_one, smul_zero, zero_add] at h
  exact h.trans_eq (by ring)

end Expansion

end SchriefferWolff

end ManyBody
