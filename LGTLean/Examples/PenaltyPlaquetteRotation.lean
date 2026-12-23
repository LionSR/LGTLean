/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteSector
import LGTLean.Reduction.DirectRotationFeshbach

/-!
# Plaquettes from a Gauss-law penalty: the effective Hamiltonian as an operator

The bosonic proposal of `LGT.PenaltyPlaquette` on the sector of `N` atoms, with the penalty
`λ Σ_n G_n²` and a family of hops `V = Σ_k t_k a†_{p k} a_{q k}`, is related in
`LGTLean.Examples.PenaltyPlaquetteSector` to the plaquette Hamiltonian `-(2 λ)⁻¹ P V² P` by a
comparison of eigenvalues. This file states the comparison between operators. The direct rotation
`U` from the low-energy spectral subspace of `H = H_G + V` to the gauge-invariant subspace gives
the effective Hamiltonian `H_eff = P U H U* P`, whose eigenvalues between `-λ / 2` and `λ / 2` are
those of `H` with the same multiplicities, and for `v = Σ_k |t_k| (N + 1) / 2 ≤ λ / 5`

`‖H_eff + (2 λ)⁻¹ P V² P‖ ≤ (125 / 8) v³ / λ²`.

A bound between operators also controls time evolutions and expectation values, which the
comparison of eigenvalues does not.

**Scope restriction (sector of fixed atom number):** that of
`LGTLean.Examples.PenaltyPlaquetteSector`; see `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760) and
`fig:Generation-of-plaquette` (lines 1815–1834); for the transformation, Bravyi, DiVincenzo and
Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675, Section `sec:SW`.

## Main definitions

* `LGT.PenaltyPlaquette.penaltySectorL`, `LGT.PenaltyPlaquette.hopsSectorL` — the penalty and the
  sum of the hops as bounded operators.
* `LGT.PenaltyPlaquette.rotatedSector` — `H_eff`.

## Main results

* `LGT.PenaltyPlaquette.norm_rotatedSector_add_plaquette_le` — the operator bound.
* `LGT.PenaltyPlaquette.finrank_eigenspace_rotatedSector` — eigenvalues and multiplicities.
-/

namespace LGT

namespace PenaltyPlaquette

open GaussPenalty GaussPenaltyBound ManyBody

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (Λ : Lattice V E) {κ : Type*} [Fintype κ]

/-- The penalty `λ Σ_n G_n²` on the sector of `N` atoms, as a bounded operator. -/
noncomputable def penaltySectorL (d : V → ℤ) (N : ℕ) (l : ℝ) :
    EuclideanSpace ℂ (sector E N) →L[ℂ] EuclideanSpace ℂ (sector E N) :=
  LinearMap.toContinuousLinearMap (penalty (gaussSector Λ d N) (l : ℂ))

variable {Λ} (h : HopFamily Λ κ) (d : V → ℤ) (N : ℕ)

/-- The hops `Σ_k t_k a†_{p k} a_{q k}` on the sector of `N` atoms, as a bounded operator. -/
noncomputable def hopsSectorL :
    EuclideanSpace ℂ (sector E N) →L[ℂ] EuclideanSpace ℂ (sector E N) :=
  LinearMap.toContinuousLinearMap (h.hops N)

/-- **The effective Hamiltonian** `H_eff = P U (H_G + V) U* P` on the sector of `N` atoms, with
`U` the direct rotation from the low-energy spectral subspace to the gauge-invariant one. -/
noncomputable def rotatedSector (l : ℝ) :
    EuclideanSpace ℂ (sector E N) →L[ℂ] EuclideanSpace ℂ (sector E N) :=
  DirectRotation.effective (gaugeSector Λ d N).starProjection
    (DirectRotationFeshbach.lowProj (penaltySectorL Λ d N l) (hopsSectorL h N) l)
    (penaltySectorL Λ d N l + hopsSectorL h N)

private theorem norm_hopsSectorL_le : ‖hopsSectorL h N‖ ≤ h.weight * (N + 1) / 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (h.bound_nonneg N) (h.norm_hops_le N)

private theorem isSelfAdjoint_hopsSectorL : IsSelfAdjoint (hopsSectorL h N) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (h.isSymmetric_hops N)

variable {l : ℝ} (hl : 0 < l) (hl5 : 5 * h.weight * (N + 1) ≤ 2 * l)
include hl hl5

/-- **The plaquette Hamiltonian in operator norm.** For a family of hops closed under reversal,
with `5 Σ_k |t_k| (N + 1) ≤ 2 λ`, the effective Hamiltonian of the direct rotation differs from
`-(2 λ)⁻¹ P V² P` by at most `(125 / 8) v³ / λ²`, with `v = Σ_k |t_k| (N + 1) / 2`. Source:
arXiv:1503.02312, lines 1749–1760 and 1815–1834, where no bound is given. -/
theorem norm_rotatedSector_add_plaquette_le (x : EuclideanSpace ℂ (sector E N)) :
    ‖rotatedSector h d N l x +
        ((l * 2 : ℝ) : ℂ)⁻¹ • (gaugeSector Λ d N).starProjection
          (hopsSectorL h N (hopsSectorL h N ((gaugeSector Λ d N).starProjection x)))‖ ≤
      125 / 8 * (h.weight * (N + 1) / 2) ^ 3 / l ^ 2 * ‖x‖ := by
  have h1 := DirectRotationFeshbach.norm_effective_add_secondOrder_le (c := 2)
    (N := penaltySectorL Λ d N l) (W := hopsSectorL h N) (isSymmetric_gaussSector Λ d N) hl
    one_pos (gap_gaussSector Λ d N) two_ne_zero (h.shifts d N) h.sum_sq_ofReal rfl rfl
    (isSelfAdjoint_hopsSectorL h N) (norm_hopsSectorL_le h N) (by rw [mul_one]; linarith) x
  rwa [mul_one] at h1

/-- **The low-energy eigenvalues of the proposal are those of the effective Hamiltonian**: for
`5 Σ_k |t_k| (N + 1) ≤ 2 λ` and `2 |e| < λ`, the multiplicity of `e` for `H_G + V` on the sector
is that of `e` for `H_eff` on the gauge-invariant subspace. -/
theorem finrank_eigenspace_rotatedSector {e : ℝ} (he : 2 * |e| < l) :
    Module.finrank ℂ (Module.End.eigenspace (h.hamiltonian d N l) (e : ℂ)) =
      Module.finrank ℂ ↥(Module.End.eigenspace
        (rotatedSector h d N l : EuclideanSpace ℂ (sector E N) →ₗ[ℂ] _) (e : ℂ) ⊓
          gaugeSector Λ d N) := by
  have h1 := DirectRotationFeshbach.finrank_eigenspace (K := gaugeSector Λ d N)
    (H₀ := penaltySectorL Λ d N l) (V := hopsSectorL h N) (Δ := l)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l))
    (penalty_apply_of_mem_gaugeSector Λ d N l) hl (gap_penalty_gaussSector Λ d N hl.le)
    (isSelfAdjoint_hopsSectorL h N) (by linarith [norm_hopsSectorL_le h N])
    (t := e) (by linarith)
  have h2 : LinearMap.range ((gaugeSector Λ d N).starProjection :
      EuclideanSpace ℂ (sector E N) →ₗ[ℂ] _) = gaugeSector Λ d N :=
    Submodule.range_starProjection _
  rw [h2] at h1
  exact h1

end PenaltyPlaquette

end LGT
