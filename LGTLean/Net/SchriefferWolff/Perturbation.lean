/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.EffectiveHamiltonian
import LGTLean.Net.SchriefferWolff.Series

/-!
# The Schrieffer–Wolff expansion of the effective Hamiltonian, with error bounds

Let `p₀` be a projection in a C*-algebra, `V` self-adjoint, and `L` an inverse of a closed
derivation `δ = [H₀, ·]` on the block-off-diagonal elements with `‖L X‖ ≤ κ ‖X‖`. The operator
`H₀` need not be bounded, nor exist: only `δ`, `p₀` and `L` occur. For real `ε` with
`5 κ ‖V‖ |ε| ≤ 1` let `S = Σ_n εⁿ S_n` be the generator of
`LGTLean.Net.SchriefferWolff.Series`. Then `S* = -S`, `‖S‖ ≤ 1 / 2`, and

* `e^S (H₀ + ε V) e^{-S} = H₀ + B(ε)` with a bounded self-adjoint block-diagonal `B(ε)`, in the form
  `δ(e^S) = e^S ε V - B(ε) e^S`;
* the effective perturbation `p₀ B(ε) p₀ = H_eff - p₀ H₀` is
  `ε p₀ V p₀ + Σ_{n ≥ 2} εⁿ H_{eff,n}`, and the error after the order `N ≥ 1` is at most
  `(5 / 8) ‖ε V‖ (5 κ ‖ε V‖)^N`.

For self-adjoint operators on a Hilbert space with a domain see
`LGTLean.Net.SchriefferWolff.UnboundedOperator`. For self-adjoint elements `H₀` and `V` of the
algebra, the spectrum of `H₀` in `s` at distance at least `Δ` from the rest, `p₀ = χ_s(H₀)` and
`κ ≥ 1 / Δ`, let `P` be the spectral projection of `H = H₀ + ε V` for the spectrum within `Δ / 2`
of that of `H₀` in `s`. Then:

* `S` is the generator of the direct rotation from `P` to `p₀`;
* `‖P - p₀‖ = sin ‖S‖ ≤ (5 / 2) κ |ε| ‖V‖`, for any position of the two parts of the spectrum;
* `p₀ e^S H e^{-S} p₀` is `p₀ H₀` plus the effective perturbation.

The coefficients are given in closed form up to the order five.

For the part of the spectrum in an interval, or more generally if one part lies in a ball and the
other outside a larger concentric ball, `ManyBody.exists_isGapInverse` provides `L` with
`κ = 1 / Δ`: the condition is then `‖ε V‖ ≤ Δ / 5` and the error after the second order is at
most `(125 / 8) ‖ε V‖³ / Δ²`. For two parts in general position
`ManyBody.exists_isGapInverse_of_hasSpectralGap` provides `L` with `κ = π / (2 Δ)`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 768–1090 (the section `sec:SW` and the perturbative expansion), in
finite dimension and for an interval. The source treats the series as formal and proves
convergence in `subs:convergence`; it states the remainder as `O(ε⁵)` (line 1073).

## Main definitions

* `ManyBody.SchriefferWolff.generatorCoeff` — `S_n`.
* `ManyBody.SchriefferWolff.effectiveCoeff` — `H_{eff,n}` for `n ≥ 2`.
* `ManyBody.SchriefferWolff.generatorSum` — `S`.
* `ManyBody.SchriefferWolff.transformedPerturbation` — `B(ε)`.
* `ManyBody.SchriefferWolff.effectivePerturbation` — `p₀ B(ε) p₀`.
* `ManyBody.SchriefferWolff.perturbedProj` — `P`.
* `ManyBody.SchriefferWolff.IsScalarOn` — `H₀` is a scalar on `p₀`, in terms of `δ`.

## Main results

* `ManyBody.SchriefferWolff.exp_generatorSum_mem_graph` — the block-diagonalization.
* `ManyBody.SchriefferWolff.hasSum_effectivePerturbation`,
  `ManyBody.SchriefferWolff.norm_effectivePerturbation_sub_sum_le` — the expansion and its
  truncation error.
* `ManyBody.SchriefferWolff.generator_eq` — the generator of the direct rotation is the series.
* `ManyBody.SchriefferWolff.norm_perturbedProj_sub_le` — the bound of `‖P - p₀‖`.
* `ManyBody.SchriefferWolff.effective_eq`,
  `ManyBody.SchriefferWolff.norm_effective_sub_sum_le` — the effective Hamiltonian of the direct
  rotation and its truncation error.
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
`Seq2`, line 970. -/
noncomputable def generatorCoeff (p₀ : A) (L : A →L[ℂ] A) (V : A) : ℕ → A :=
  ManyBody.generatorCoeff L (diag p₀ V) (offDiag p₀ V)

/-- **The coefficients `H_{eff,n}`** of the effective Hamiltonian for `n ≥ 2`,
`H_{eff,n} = Σ_k b_k p₀ (ad S)^k (V_od)_{n-1} p₀`. The values at `n = 0, 1` are zero; the terms
`p₀ H₀ p₀ + ε p₀ V p₀` are written separately, as in the source. Source: arXiv:1105.0675,
`Heff`, line 981. -/
noncomputable def effectiveCoeff (p₀ : A) (L : A →L[ℂ] A) (V : A) (n : ℕ) : A :=
  p₀ * transformedCoeff L (diag p₀ V) (offDiag p₀ V) (n - 1) * p₀

/-- The spectral projection of `H₀ + ε V` for the spectrum within `Δ / 2` of that of `H₀` in `s`.
Source: arXiv:1105.0675, lines 783–786, with the correction of
`docs/paper-gaps/bdl11_interval_margins.tex`. -/
noncomputable def perturbedProj (H₀ V : A) (s : Set ℝ) (Δ ε : ℝ) : A :=
  spectralProj (nearSpectrum H₀ s (Δ / 2)) (H₀ + (ε : ℂ) • V)

/-! ### Closed forms -/

section Closed

variable {p₀ H₀ : A} {δ : A →ₗ.[ℂ] A} {κ : ℝ} {L : A →L[ℂ] A} (V : A)

private theorem nestedLie_one {R : Type*} [Ring R] (S : ℕ → R) (X : R) (n : ℕ) :
    nestedLie S (Pi.single 0 X) 1 n = ⁅S n, X⁆ := by
  rw [nestedLie, sum_eq_single (n, 0)]
  · rfl
  · intro ij hij hne
    have h1 := mem_antidiagonal.mp hij
    have h2 : ij.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using h1) h)
    simp [nestedLie, h2, Ring.lie_def]
  · simp

theorem generatorCoeff_zero : generatorCoeff p₀ L V 0 = 0 :=
  ManyBody.generatorCoeff_zero _ _ _

/-- `S_1 = L V`. Source: arXiv:1105.0675, line 967. -/
theorem generatorCoeff_one (hL : IsDerivationInverse p₀ δ κ L) : generatorCoeff p₀ L V 1 = L V := by
  rw [generatorCoeff, ManyBody.generatorCoeff_succ, ManyBody.generatorCoeff_zero]
  simp [cothCoeff_zero, nestedLie, Ring.lie_def, hL.apply_offDiag]

/-- `S_2 = -L [V_d, S_1]`. Source: arXiv:1105.0675, line 968. -/
theorem generatorCoeff_two :
    generatorCoeff p₀ L V 2 = -L ⁅diag p₀ V, generatorCoeff p₀ L V 1⁆ := by
  rw [generatorCoeff, ManyBody.generatorCoeff_succ]
  simp [sum_range_succ, cothCoeff_zero, cothCoeff_one, nestedLie]

private theorem nestedLie_two_two (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S (Pi.single 0 X) 2 2 = ⁅S 1, ⁅S 1, X⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, nestedLie_one, h0, Ring.lie_def]

private theorem nestedLie_two_three (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S (Pi.single 0 X) 2 3 = ⁅S 1, ⁅S 2, X⁆⁆ + ⁅S 2, ⁅S 1, X⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero, nestedLie_one, h0, Ring.lie_def]
  noncomm_ring

private theorem nestedLie_two_one (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S (Pi.single 0 X) 2 1 = 0 :=
  nestedLie_eq_zero h0 (Pi.single 0 X) (by norm_num)

private theorem nestedLie_three_three (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S (Pi.single 0 X) 3 3 = ⁅S 1, ⁅S 1, ⁅S 1, X⁆⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, nestedLie_two_two S h0, nestedLie_two_one S h0,
    nestedLie_eq_zero h0 (Pi.single 0 X) (show 0 < 2 by norm_num), h0, Ring.lie_def]

private theorem nestedLie_three_four (S : ℕ → A) (h0 : S 0 = 0) (X : A) :
    nestedLie S (Pi.single 0 X) 3 4 = ⁅S 1, ⁅S 1, ⁅S 2, X⁆⁆⁆ + ⁅S 1, ⁅S 2, ⁅S 1, X⁆⁆⁆ +
      ⁅S 2, ⁅S 1, ⁅S 1, X⁆⁆⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero, nestedLie_two_two S h0, nestedLie_two_one S h0,
    nestedLie_two_three S h0, nestedLie_eq_zero h0 (Pi.single 0 X) (show 0 < 2 by norm_num), h0,
    Ring.lie_def]
  noncomm_ring

/-- `S_3 = -L [V_d, S_2] + (1 / 3) L [S_1, [S_1, V_od]]`. Source: arXiv:1105.0675, line 996. -/
theorem generatorCoeff_three :
    generatorCoeff p₀ L V 3 = -L ⁅diag p₀ V, generatorCoeff p₀ L V 2⁆ + (1 / 3 : ℂ) •
      L ⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆ := by
  have h0 : generatorCoeff p₀ L V 0 = 0 := generatorCoeff_zero V
  refine (ManyBody.generatorCoeff_succ _ _ _ _).trans ?_
  change L (-⁅diag p₀ V, generatorCoeff p₀ L V 2⁆ + ∑ k ∈ range 3, (cothCoeff k : ℂ) •
    nestedLie (generatorCoeff p₀ L V) (Pi.single 0 (offDiag p₀ V)) k 2) = _
  simp only [sum_range_succ, sum_range_zero, nestedLie_two_two _ h0, cothCoeff_one,
    cothCoeff_two]
  simp [nestedLie]

/-- `S_4 = -L [V_d, S_3] + (1 / 3) L ([S_1, [S_2, V_od]] + [S_2, [S_1, V_od]])`. Source:
arXiv:1105.0675, line 997. -/
theorem generatorCoeff_four :
    generatorCoeff p₀ L V 4 = -L ⁅diag p₀ V, generatorCoeff p₀ L V 3⁆ + (1 / 3 : ℂ) •
      L (⁅generatorCoeff p₀ L V 1, ⁅generatorCoeff p₀ L V 2, offDiag p₀ V⁆⁆ +
        ⁅generatorCoeff p₀ L V 2, ⁅generatorCoeff p₀ L V 1, offDiag p₀ V⁆⁆) := by
  have h0 : generatorCoeff p₀ L V 0 = 0 := generatorCoeff_zero V
  refine (ManyBody.generatorCoeff_succ _ _ _ _).trans ?_
  change L (-⁅diag p₀ V, generatorCoeff p₀ L V 3⁆ + ∑ k ∈ range 4, (cothCoeff k : ℂ) •
    nestedLie (generatorCoeff p₀ L V) (Pi.single 0 (offDiag p₀ V)) k 3) = _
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
theorem effectiveCoeff_three' (hL : IsDerivationInverse p₀ δ κ L) : effectiveCoeff p₀ L V 3 =
    (1 / 2 : ℂ) • (p₀ * ⁅offDiag p₀ V, L ⁅diag p₀ V, L V⁆⁆ * p₀) := by
  rw [effectiveCoeff_three, generatorCoeff_two, generatorCoeff_one V hL, lie_neg']

/-- The fourth order in terms of `S_1`:
`H_{eff,4} = p₀ (-(1 / 2) [V_od, L [V_d, L [V_d, S_1]]] - (1 / 6) [V_od, L [S_1, [S_1, V_od]]]
- (1 / 24) [S_1, [S_1, [S_1, V_od]]]) p₀`. Source: arXiv:1105.0675, `Heff4`, line 1022, with the
values of the coefficients inserted (lines 1066–1074). -/
theorem effectiveCoeff_four' (hL : IsDerivationInverse p₀ δ κ L) : effectiveCoeff p₀ L V 4 =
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

/-- **`H₀` is a scalar on `p₀`**, expressed by the derivation `δ = [H₀, ·]`: it vanishes on the
elements `X = p₀ X p₀` of its domain. -/
def IsScalarOn (p₀ : A) (δ : A →ₗ.[ℂ] A) : Prop :=
  ∀ ⦃X Y : A⦄, (X, Y) ∈ δ.graph → p₀ * X * p₀ = X → Y = 0

theorem isScalarOn_inner {t : ℂ} (hc : Commute p₀ H₀) (ht : H₀ * p₀ = t • p₀) :
    IsScalarOn p₀ (innerDerivation H₀) := by
  intro X Y h hX
  have ht' : p₀ * H₀ = t • p₀ := hc.eq.trans ht
  rw [← mem_graph_innerDerivation.mp h, ← hX, Ring.lie_def, mul_assoc (p₀ * X), ht',
    ← mul_assoc, ← mul_assoc, ht]
  simp only [mul_smul_comm, smul_mul_assoc, sub_self]

variable {V} (hp : IsIdempotentElem p₀) (hδ : IsClosedDerivation δ)
  (hL : IsDerivationInverse p₀ δ κ L) (hp₀ : (p₀, 0) ∈ δ.graph) (ht : IsScalarOn p₀ δ)
include hp hδ hL hp₀ ht

/-- **Moving the energy denominator** when `H₀` is a scalar on `p₀`:
`p₀ L(X) 𝒪(Y) p₀ = -p₀ 𝒪(X) L(Y) p₀`. -/
theorem mul_apply_mul_offDiag (X Y : A) :
    p₀ * L X * offDiag p₀ Y * p₀ = -(p₀ * offDiag p₀ X * L Y * p₀) := by
  have h1 := hδ.mul_mem (hδ.mul_mem hp₀ (hδ.mul_mem (hL.mem_graph X) (hL.mem_graph Y))) hp₀
  have h2 := ht h1 (by simp only [mul_assoc, hp.eq]; simp only [← mul_assoc, hp.eq])
  rw [zero_mul, zero_add, mul_zero, add_zero, mul_add, add_mul, ← mul_assoc, ← mul_assoc] at h2
  exact eq_neg_of_add_eq_zero_right h2

/-- The identity `p₀ [L(X), 𝒪(Y)] p₀ = -p₀ [𝒪(X), L(Y)] p₀` when `H₀` is a scalar on `p₀`.
Source: arXiv:1105.0675, `nice_ident`, line 1054. -/
theorem mul_lie_apply_offDiag_mul (X Y : A) :
    p₀ * ⁅L X, offDiag p₀ Y⁆ * p₀ = -(p₀ * ⁅offDiag p₀ X, L Y⁆ * p₀) := by
  have h1 := mul_apply_mul_offDiag hp hδ hL hp₀ ht X Y
  have h2 := mul_apply_mul_offDiag hp hδ hL hp₀ ht Y X
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc]
  rw [h1, h2]
  abel

/-- **The second order for a scalar low-energy part**, `H_{eff,2} = -p₀ V S_1 p₀`. -/
theorem effectiveCoeff_two_eq_neg_mul : effectiveCoeff p₀ L V 2 = -(p₀ * V * L V * p₀) := by
  have h1 := mul_apply_mul_offDiag hp hδ hL hp₀ ht V V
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

/-- **The fourth order for a scalar low-energy part**,
`H_{eff,4} = p₀ ((1 / 8) [S_1, [S_1, [S_1, V_od]]] - (1 / 2) [V_od, L [V_d, L [V_d, S_1]]]) p₀`.
Source: arXiv:1105.0675, `Heff4simple`, line 1061. -/
theorem effectiveCoeff_four_of_scalar : effectiveCoeff p₀ L V 4 =
    (1 / 8 : ℂ) • (p₀ * ⁅L V, ⁅L V, ⁅L V, offDiag p₀ V⁆⁆⁆ * p₀) -
      (1 / 2 : ℂ) • (p₀ * ⁅offDiag p₀ V, L ⁅diag p₀ V, L ⁅diag p₀ V, L V⁆⁆⁆ * p₀) := by
  have h1 : IsOffDiag p₀ ⁅L V, ⁅L V, offDiag p₀ V⁆⁆ :=
    (hL.isOffDiag V).lie ((hL.isOffDiag V).commute_lie (isOffDiag_offDiag hp V))
  have h2 := mul_lie_apply_offDiag_mul hp hδ hL hp₀ ht V ⁅L V, ⁅L V, offDiag p₀ V⁆⁆
  rw [h1.offDiag_eq hp] at h2
  rw [effectiveCoeff_four' V hL, h2]
  module

end Closed

/-! ### The expansion -/

section General

variable {p₀ V : A} {δ : A →ₗ.[ℂ] A} {κ ε : ℝ} {L : A →L[ℂ] A}

private theorem star_generatorCoeff (hp : IsSelfAdjoint p₀) (hδ : IsSkewSymmetric δ)
    (hV : IsSelfAdjoint V) (hL : IsDerivationInverse p₀ δ κ L) (n : ℕ) :
    star (generatorCoeff p₀ L V n) = -generatorCoeff p₀ L V n := by
  have hD : star (diag p₀ V) = diag p₀ V := by rw [star_diag hp, hV.star_eq]
  have hW : star (offDiag p₀ V) = offDiag p₀ V := by rw [star_offDiag hp, hV.star_eq]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [generatorCoeff_zero, star_zero, neg_zero]
    | succ n =>
      have hN : ∀ k m, m ≤ n →
          star (nestedLie (generatorCoeff p₀ L V) (Pi.single 0 (offDiag p₀ V)) k m) =
          nestedLie (generatorCoeff p₀ L V) (Pi.single 0 (offDiag p₀ V)) k m := by
        intro k
        induction k with
        | zero =>
          intro m _
          rcases m with _ | m
          · exact hW
          · exact star_zero A
        | succ k ihk =>
          intro m hm
          rw [nestedLie, star_sum]
          refine sum_congr rfl fun ij hij ↦ ?_
          have h1 := mem_antidiagonal.mp hij
          rw [Ring.lie_def, star_sub, star_mul, star_mul, ihk _ (by omega), ih _ (by omega)]
          noncomm_ring
      have h1 : generatorCoeff p₀ L V (n + 1) = L (-⁅diag p₀ V, generatorCoeff p₀ L V n⁆ +
          ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
            nestedLie (generatorCoeff p₀ L V) (Pi.single 0 (offDiag p₀ V)) k n) :=
        ManyBody.generatorCoeff_succ _ _ _ _
      have h2 : ∀ X : A, star X = X → star (L X) = -L X := fun X hX ↦ by
        have h3 := hL.apply_star hp hδ X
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

/-- The sum of the series of the generator. -/
noncomputable def generatorSum (p₀ : A) (L : A →L[ℂ] A) (V : A) (ε : ℝ) : A :=
  generatorSeries L (diag p₀ V) (offDiag p₀ V) ε

/-- **The block-diagonal perturbation** `B(ε) = ε V_d + ε tanh (ad S / 2) (V_od)`, a bounded
element with `e^S (H₀ + ε V) e^{-S} = H₀ + B(ε)`. Source: arXiv:1105.0675, `transformed1`,
line 921. -/
noncomputable def transformedPerturbation (p₀ : A) (L : A →L[ℂ] A) (V : A) (ε : ℝ) : A :=
  (ε : ℂ) • diag p₀ V + (ε : ℂ) • evalSeries tanhSeries (adMap (generatorSum p₀ L V ε))
    (offDiag p₀ V)

/-- **The effective perturbation** `p₀ B(ε) p₀`, which is `H_eff - p₀ H₀`. It is bounded also if
`H₀` is not. Source: arXiv:1105.0675, `Heff`, line 981. -/
noncomputable def effectivePerturbation (p₀ : A) (L : A →L[ℂ] A) (V : A) (ε : ℝ) : A :=
  p₀ * transformedPerturbation p₀ L V ε * p₀

variable (hp : IsStarProjection p₀) (hL : IsDerivationInverse p₀ δ κ L) (hκ : 0 ≤ κ)
  (hε : 5 * κ * ‖V‖ * |ε| ≤ 1)
include hp hκ hε

omit hκ in
private theorem setup : ‖diag p₀ V‖ ≤ ‖V‖ ∧ ‖offDiag p₀ V‖ ≤ ‖V‖ ∧
    5 * κ * ‖V‖ * ‖(ε : ℂ)‖ ≤ 1 :=
  ⟨norm_diag_le hp V, norm_offDiag_le hp V, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩

include hL

/-- `‖S‖ ≤ (5 / 2) κ |ε| ‖V‖ ≤ 1 / 2`. -/
theorem norm_generatorSum_le : ‖generatorSum p₀ L V ε‖ ≤ 5 / 2 * κ * ‖V‖ * |ε| := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have := norm_generatorSeries_le hκ hL h2 h3 h4
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- The generator is block-off-diagonal. -/
theorem isOffDiag_generatorSum : IsOffDiag p₀ (generatorSum p₀ L V ε) := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  exact isOffDiag_generatorSeries hκ hL h2 h3 h4

/-- **Truncation of the generator**: the error after the order `N` is at most
`(5 κ ‖ε V‖)^{N+1} / 2`. -/
theorem norm_generatorSum_sub_sum_le (N : ℕ) :
    ‖generatorSum p₀ L V ε - ∑ n ∈ range (N + 1), (ε : ℂ) ^ n • generatorCoeff p₀ L V n‖ ≤
      (5 * κ * ‖V‖ * |ε|) ^ (N + 1) / 2 := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have := norm_generatorSeries_sub_sum_le hκ hL h2 h3 h4 N
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- The generator is antihermitian. Source: arXiv:1105.0675, `Sseries`, line 956. -/
theorem star_generatorSum (hδ : IsSkewSymmetric δ) (hV : IsSelfAdjoint V) :
    star (generatorSum p₀ L V ε) = -generatorSum p₀ L V ε := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have h := (summable_generatorSeries hκ hL h2 h3 h4).of_norm.hasSum
  refine h.star.unique (h.neg.congr_fun fun n ↦ ?_)
  have h5 := star_generatorCoeff hp.isSelfAdjoint hδ hV hL n
  rw [generatorCoeff] at h5
  rw [star_smul, h5, star_pow, Complex.star_def, Complex.conj_ofReal, smul_neg]

/-- **The block-diagonalization for a closed derivation** `δ`, to be read as `[H₀, ·]`:
`δ(e^S) = e^S ε V - B(ε) e^S`. Source: arXiv:1105.0675, `transformed1`, line 921. -/
theorem exp_generatorSum_mem_graph (hδ : IsClosedDerivation δ) :
    (NormedSpace.exp (generatorSum p₀ L V ε),
      NormedSpace.exp (generatorSum p₀ L V ε) * ((ε : ℂ) • V) -
        transformedPerturbation p₀ L V ε * NormedSpace.exp (generatorSum p₀ L V ε)) ∈
          δ.graph := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have h := exp_generatorSeries_mem_graph hκ hL h2 h3 h4 hδ hp.isIdempotentElem
    (commute_diag hp.isIdempotentElem V) (isOffDiag_offDiag hp.isIdempotentElem V)
  rwa [diag_add_offDiag] at h

/-- The block-diagonal perturbation commutes with `p₀`. -/
theorem commute_transformedPerturbation : Commute p₀ (transformedPerturbation p₀ L V ε) := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  exact ((commute_diag hp.isIdempotentElem V).smul_right _).add_right
    ((commute_transformed hκ hL h2 h3 h4 (isOffDiag_offDiag hp.isIdempotentElem V)).smul_right _)

/-- `‖B(ε)‖ ≤ (13 / 8) ‖ε V‖`. -/
theorem norm_transformedPerturbation_le :
    ‖transformedPerturbation p₀ L V ε‖ ≤ 13 / 8 * (|ε| * ‖V‖) := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have h5 := norm_transformed_le hκ hL h2 h3 h4
  rw [Complex.norm_real, Real.norm_eq_abs] at h5
  have h6 : ‖(ε : ℂ) • diag p₀ V‖ ≤ |ε| * ‖V‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  exact (norm_add_le _ _).trans ((add_le_add h6 h5).trans_eq (by ring))

/-- The block-diagonal perturbation is self-adjoint. -/
theorem isSelfAdjoint_transformedPerturbation (hδ : IsSkewSymmetric δ) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (transformedPerturbation p₀ L V ε) := by
  have hS := star_generatorSum hp hL hκ hε hδ hV
  have hn : ‖generatorSum p₀ L V ε‖ ≤ 1 / 2 := by
    linarith [norm_generatorSum_le hp hL hκ hε]
  have h1 : ∀ k, star ((adMap (generatorSum p₀ L V ε) ^ k) (offDiag p₀ V)) =
      (adMap (generatorSum p₀ L V ε) ^ k) (offDiag p₀ V) := fun k ↦ by
    induction k with
    | zero => simp [star_offDiag hp.isSelfAdjoint, hV.star_eq]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, adMap_apply, Ring.lie_def, star_sub, star_mul, star_mul,
        ih, hS]
      noncomm_ring
  have h2 := hasSum_evalSeries_adMap hn isAbsSummable_tanhSeries (offDiag p₀ V)
  have h3 : star (evalSeries tanhSeries (adMap (generatorSum p₀ L V ε)) (offDiag p₀ V)) =
      evalSeries tanhSeries (adMap (generatorSum p₀ L V ε)) (offDiag p₀ V) :=
    h2.star.unique (h2.congr_fun fun k ↦ by
      rw [star_smul, h1, Complex.star_def, Complex.conj_ofReal])
  rw [transformedPerturbation, IsSelfAdjoint, star_add, star_smul, star_smul, h3,
    star_diag hp.isSelfAdjoint, hV.star_eq, Complex.star_def, Complex.conj_ofReal]

omit hL hκ hε in
private theorem effectivePerturbation_eq : effectivePerturbation p₀ L V ε =
    (ε : ℂ) • (p₀ * V * p₀) + p₀ * ((ε : ℂ) • evalSeries tanhSeries
      (adMap (generatorSum p₀ L V ε)) (offDiag p₀ V)) * p₀ := by
  have h1 : p₀ * diag p₀ V * p₀ = p₀ * V * p₀ := by
    have h2 := ((isOffDiag_iff hp.isIdempotentElem).mp
      (isOffDiag_offDiag hp.isIdempotentElem V)).1
    conv_rhs => rw [← diag_add_offDiag p₀ V]
    rw [mul_add, add_mul, h2, add_zero]
  rw [effectivePerturbation, transformedPerturbation, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, h1]

/-- **The expansion of the effective perturbation**,
`H_eff - p₀ H₀ = ε p₀ V p₀ + Σ_n εⁿ H_{eff,n}`, absolutely convergent for `5 κ ‖V‖ |ε| ≤ 1`.
Source: arXiv:1105.0675, `Heff`, line 981. -/
theorem hasSum_effectivePerturbation :
    HasSum (fun n ↦ (ε : ℂ) ^ n • effectiveCoeff p₀ L V n)
      (effectivePerturbation p₀ L V ε - (ε : ℂ) • (p₀ * V * p₀)) := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have h := (((hasSum_transformedCoeff hκ hL h2 h3 h4).const_smul (ε : ℂ)).mul_left
    p₀).mul_right p₀
  rw [effectivePerturbation_eq hp, add_sub_cancel_left]
  rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton]
  have h5 : effectiveCoeff p₀ L V 0 = 0 := effectiveCoeff_one V
  rw [h5, smul_zero, sub_zero]
  refine h.congr_fun fun n ↦ ?_
  rw [effectiveCoeff, Nat.add_sub_cancel, smul_smul, ← pow_succ', mul_smul_comm, smul_mul_assoc]

/-- **The truncation error of the effective perturbation**: after the order `N + 1` it is at most
`(5 / 8) ‖ε V‖ (5 κ ‖ε V‖)^{N+1}`, for every `N`. The source has `O(ε⁵)` after the fourth order,
arXiv:1105.0675, line 1073. -/
theorem norm_effectivePerturbation_sub_sum_le (N : ℕ) :
    ‖effectivePerturbation p₀ L V ε - ((ε : ℂ) • (p₀ * V * p₀) +
        ∑ n ∈ range (N + 2), (ε : ℂ) ^ n • effectiveCoeff p₀ L V n)‖ ≤
      5 / 8 * (|ε| * ‖V‖) * (5 * κ * ‖V‖ * |ε|) ^ (N + 1) := by
  obtain ⟨h2, h3, h4⟩ := setup hp hε
  have h := norm_transformed_sub_sum_le hκ hL h2 h3 h4 N
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  refine le_trans ?_ h
  have h5 : effectiveCoeff p₀ L V 0 = 0 := effectiveCoeff_one V
  rw [effectivePerturbation_eq hp, add_sub_add_left_eq_sub, sum_range_succ', h5, smul_zero,
    add_zero]
  have h6 : ∀ X : A, ‖p₀ * X * p₀‖ ≤ ‖X‖ := fun X ↦
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp.norm_le)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le))
  refine le_trans (le_of_eq ?_) (h6 _)
  rw [mul_sub, sub_mul, mul_sum, sum_mul]
  congr 2
  refine sum_congr rfl fun n _ ↦ ?_
  rw [effectiveCoeff, Nat.add_sub_cancel, mul_smul_comm, smul_mul_assoc]

/-- **Second order with error bound**:
`‖H_eff - p₀ H₀ - ε p₀ V p₀ - ε² H_{eff,2}‖ ≤ (125 / 8) κ² ‖ε V‖³`. -/
theorem norm_effectivePerturbation_sub_second_order_le :
    ‖effectivePerturbation p₀ L V ε - ((ε : ℂ) • (p₀ * V * p₀) +
        (ε : ℂ) ^ 2 • effectiveCoeff p₀ L V 2)‖ ≤ 125 / 8 * κ ^ 2 * (|ε| * ‖V‖) ^ 3 := by
  have h := norm_effectivePerturbation_sub_sum_le hp hL hκ hε 1
  have h5 : effectiveCoeff p₀ L V 0 = 0 := effectiveCoeff_one V
  simp only [sum_range_succ, sum_range_zero, h5, effectiveCoeff_one, smul_zero, zero_add] at h
  exact h.trans_eq (by ring)

/-- **Fourth order with error bound**: the error after the terms of the orders two, three and four
is at most `(3125 / 8) κ⁴ ‖ε V‖⁵`. -/
theorem norm_effectivePerturbation_sub_fourth_order_le :
    ‖effectivePerturbation p₀ L V ε - ((ε : ℂ) • (p₀ * V * p₀) +
        ((ε : ℂ) ^ 2 • effectiveCoeff p₀ L V 2 + (ε : ℂ) ^ 3 • effectiveCoeff p₀ L V 3 +
          (ε : ℂ) ^ 4 • effectiveCoeff p₀ L V 4))‖ ≤ 3125 / 8 * κ ^ 4 * (|ε| * ‖V‖) ^ 5 := by
  have h := norm_effectivePerturbation_sub_sum_le hp hL hκ hε 3
  have h5 : effectiveCoeff p₀ L V 0 = 0 := effectiveCoeff_one V
  simp only [sum_range_succ, sum_range_zero, h5, effectiveCoeff_one, smul_zero, zero_add] at h
  exact h.trans_eq (by ring)

end General

/-! ### Elements of the algebra -/

section Expansion

variable {H₀ V : A} {s : Set ℝ} {Δ κ ε : ℝ} {L : A →L[ℂ] A}
  (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hs : HasSpectralGap H₀ s Δ) (hΔ : 0 < Δ)
  (hL : IsGapInverse (spectralProj s H₀) H₀ κ L) (hκ : Δ⁻¹ ≤ κ) (hε : 5 * κ * ‖V‖ * |ε| ≤ 1)
include hs hΔ hL hκ hε

omit hs hL in
/-- The condition implies `‖ε V‖ ≤ Δ / 5`. -/
private theorem five_mul_le : 5 * (|ε| * ‖V‖) ≤ Δ := by
  have h1 : Δ⁻¹ * (5 * (|ε| * ‖V‖)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hκ (by positivity)).trans (by linarith)
  rwa [inv_mul_le_iff₀ hΔ, mul_one] at h1

/-- The transformed Hamiltonian. Source: arXiv:1105.0675, `transformed1`, line 921. -/
theorem exp_generatorSum_conj :
    NormedSpace.exp (generatorSum (spectralProj s H₀) L V ε) * (H₀ + (ε : ℂ) • V) *
        NormedSpace.exp (-generatorSum (spectralProj s H₀) L V ε) =
      H₀ + transformedPerturbation (spectralProj s H₀) L V ε := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hκ' : 0 ≤ κ := (inv_pos.mpr hΔ).le.trans hκ
  have h := mem_graph_innerDerivation.mp
    (exp_generatorSum_mem_graph hp hL hκ' hε (isClosedDerivation_inner H₀))
  rw [Ring.lie_def, sub_eq_sub_iff_add_eq_add] at h
  rw [mul_add, add_comm (_ * H₀), ← h, ← add_mul, mul_assoc, DirectRotation.exp_mul_exp_neg,
    mul_one]

include hH hV

/-- **`e^S` rotates the perturbed spectral projection into the unperturbed one**,
`e^S P e^{-S} = p₀`. -/
theorem exp_generatorSum_conj_perturbedProj :
    NormedSpace.exp (generatorSum (spectralProj s H₀) L V ε) * perturbedProj H₀ V s Δ ε *
      NormedSpace.exp (-generatorSum (spectralProj s H₀) L V ε) = spectralProj s H₀ := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hκ' : 0 ≤ κ := (inv_pos.mpr hΔ).le.trans hκ
  have h5 := five_mul_le hΔ hκ hε
  have hconj := exp_generatorSum_conj hs hΔ hL hκ hε
  have hb : IsSelfAdjoint (H₀ + (ε : ℂ) • V) := by
    refine hH.add ?_
    rw [IsSelfAdjoint, star_smul, hV.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hbn : ‖H₀ + (ε : ℂ) • V - H₀‖ = |ε| * ‖V‖ := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hB := isSelfAdjoint_transformedPerturbation hp hL hκ' hε (isSkewSymmetric_inner hH) hV
  have hBn := norm_transformedPerturbation_le hp hL hκ' hε
  have hBc := commute_transformedPerturbation hp hL hκ' hε
  set S := generatorSum (spectralProj s H₀) L V ε
  set T := H₀ + transformedPerturbation (spectralProj s H₀) L V ε
  have hT : IsSelfAdjoint T := hH.add hB
  have hTn : ‖T - H₀‖ ≤ 13 / 8 * (|ε| * ‖V‖) := by
    rwa [add_sub_cancel_left]
  have hTc : Commute (spectralProj s H₀) T := (commute_spectralProj s H₀).add_right hBc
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
to the unperturbed one. Source: arXiv:1105.0675, lines 880–882 and 944–984. -/
theorem generator_eq : DirectRotation.generator (spectralProj s H₀) (perturbedProj H₀ V s Δ ε) =
    generatorSum (spectralProj s H₀) L V ε := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hκ' : 0 ≤ κ := (inv_pos.mpr hΔ).le.trans hκ
  refine (DirectRotation.eq_generator hp (isStarProjection_perturbedProj hH hs hΔ hκ hε)
    (star_generatorSum hp hL hκ' hε (isSkewSymmetric_inner hH) hV)
    (isOffDiag_generatorSum hp hL hκ' hε)
    (exp_generatorSum_conj_perturbedProj hH hV hs hΔ hL hκ hε) ?_).symm
  linarith [norm_generatorSum_le hp hL hκ' hε, Real.pi_gt_three]

/-- **The perturbation of the spectral projection** for any position of the two parts of the
spectrum: `‖P - p₀‖ ≤ (5 / 2) κ |ε| ‖V‖ ≤ 1 / 2`. -/
theorem norm_perturbedProj_sub_le :
    ‖perturbedProj H₀ V s Δ ε - spectralProj s H₀‖ ≤ 5 / 2 * κ * ‖V‖ * |ε| := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hκ' : 0 ≤ κ := (inv_pos.mpr hΔ).le.trans hκ
  have h5 := norm_generatorSum_le hp hL hκ' hε
  rw [DirectRotation.norm_sub_eq_sin hp
    (star_generatorSum hp hL hκ' hε (isSkewSymmetric_inner hH) hV)
    (isOffDiag_generatorSum hp hL hκ' hε)
    (exp_generatorSum_conj_perturbedProj hH hV hs hΔ hL hκ hε)
    (by linarith [Real.pi_gt_three])]
  exact (Real.sin_le (norm_nonneg _)).trans h5

theorem norm_perturbedProj_sub_lt_one :
    ‖perturbedProj H₀ V s Δ ε - spectralProj s H₀‖ < 1 :=
  (norm_perturbedProj_sub_le hH hV hs hΔ hL hκ hε).trans_lt (by linarith)

/-- **The effective Hamiltonian of the direct rotation** is `p₀ H₀` plus the effective
perturbation, so that the expansion `ManyBody.SchriefferWolff.hasSum_effectivePerturbation` and its
truncation error apply. -/
theorem effective_eq :
    DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
        (H₀ + (ε : ℂ) • V) =
      spectralProj s H₀ * H₀ + effectivePerturbation (spectralProj s H₀) L V ε := by
  have hpp : spectralProj s H₀ * spectralProj s H₀ = spectralProj s H₀ :=
    (isStarProjection_spectralProj hs hΔ).isIdempotentElem
  rw [DirectRotation.effective, DirectRotation.star_rotation, DirectRotation.rotation,
    generator_eq hH hV hs hΔ hL hκ hε, exp_generatorSum_conj hs hΔ hL hκ hε, mul_add, add_mul,
    mul_assoc _ H₀, ← (commute_spectralProj s H₀).eq, ← mul_assoc, hpp, effectivePerturbation]

/-- **The truncation error of the effective Hamiltonian**: after the order `N + 1` it is at most
`(5 / 8) ‖ε V‖ (5 κ ‖ε V‖)^{N+1}`, for every `N`. The source has `O(ε⁵)` after the fourth order,
arXiv:1105.0675, line 1073. -/
theorem norm_effective_sub_sum_le (N : ℕ) :
    ‖DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
          (H₀ + (ε : ℂ) • V) -
        (spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀) +
          ∑ n ∈ range (N + 2), (ε : ℂ) ^ n • effectiveCoeff (spectralProj s H₀) L V n)‖ ≤
      5 / 8 * (|ε| * ‖V‖) * (5 * κ * ‖V‖ * |ε|) ^ (N + 1) := by
  rw [effective_eq hH hV hs hΔ hL hκ hε, add_assoc, add_sub_add_left_eq_sub]
  exact norm_effectivePerturbation_sub_sum_le (isStarProjection_spectralProj hs hΔ) hL
    ((inv_pos.mpr hΔ).le.trans hκ) hε N

/-- **Second order with error bound**:
`‖H_eff - p₀ H₀ - ε p₀ V p₀ - ε² H_{eff,2}‖ ≤ (125 / 8) κ² ‖ε V‖³`. -/
theorem norm_effective_sub_second_order_le :
    ‖DirectRotation.effective (spectralProj s H₀) (perturbedProj H₀ V s Δ ε)
          (H₀ + (ε : ℂ) • V) -
        (spectralProj s H₀ * H₀ + (ε : ℂ) • (spectralProj s H₀ * V * spectralProj s H₀) +
          (ε : ℂ) ^ 2 • effectiveCoeff (spectralProj s H₀) L V 2)‖ ≤
      125 / 8 * κ ^ 2 * (|ε| * ‖V‖) ^ 3 := by
  rw [effective_eq hH hV hs hΔ hL hκ hε, add_assoc, add_sub_add_left_eq_sub]
  exact norm_effectivePerturbation_sub_second_order_le (isStarProjection_spectralProj hs hΔ) hL
    ((inv_pos.mpr hΔ).le.trans hκ) hε

end Expansion

end SchriefferWolff

end ManyBody
