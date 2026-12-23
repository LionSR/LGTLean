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
`λ Σ_n G_n²` and `|κ|` hops of unit amplitude, is related in
`LGTLean.Examples.PenaltyPlaquetteSector` to the plaquette Hamiltonian `-(2 λ)⁻¹ P V² P` by a
comparison of eigenvalues. This file states the comparison between operators. The direct rotation
`U` from the low-energy spectral subspace of `H = H_G + V` to the gauge-invariant subspace gives
the effective Hamiltonian `H_eff = P U H U* P`, whose eigenvalues between `-λ / 2` and `λ / 2` are
those of `H` with the same multiplicities, and for `v = |κ| (N + 1) / 2 ≤ λ / 5`

`‖H_eff + (2 λ)⁻¹ P V² P‖ ≤ (125 / 8) v³ / λ²`.

A bound between operators also controls time evolutions and expectation values, which the
comparison of eigenvalues does not.

**Scope restriction (sector of fixed atom number, uniform couplings):** that of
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

/-- The sum of the hops `Σ_k a†_{p k} a_{q k}` on the sector of `N` atoms, as a bounded
operator. -/
noncomputable def hopsSectorL (N : ℕ) (p q : κ → E) :
    EuclideanSpace ℂ (sector E N) →L[ℂ] EuclideanSpace ℂ (sector E N) :=
  LinearMap.toContinuousLinearMap (∑ k, hopSector N (p k) (q k))

/-- **The effective Hamiltonian** `H_eff = P U (H_G + V) U* P` on the sector of `N` atoms, with
`U` the direct rotation from the low-energy spectral subspace to the gauge-invariant one. -/
noncomputable def rotatedSector (d : V → ℤ) (N : ℕ) (l : ℝ) (p q : κ → E) :
    EuclideanSpace ℂ (sector E N) →L[ℂ] EuclideanSpace ℂ (sector E N) :=
  DirectRotation.effective (gaugeInvariant (gaussSector Λ d N)).starProjection
    (DirectRotationFeshbach.lowProj (penaltySectorL Λ d N l) (hopsSectorL N p q) l)
    (penaltySectorL Λ d N l + hopsSectorL N p q)

variable {Λ}

omit [Fintype V] [DecidableEq V] in
private theorem norm_hopsSectorL_le (N : ℕ) {p q : κ → E} (hpq : ∀ k, p k ≠ q k) :
    ‖hopsSectorL N p q‖ ≤ Fintype.card κ * (N + 1) / 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_sum_hopSector_le N hpq)

omit [Fintype V] [DecidableEq V] in
private theorem isSelfAdjoint_hopsSectorL (N : ℕ) {p q : κ → E} (σ : κ ≃ κ)
    (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) : IsSelfAdjoint (hopsSectorL N p q) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_sum_hopSector N σ hσ)

/-- **The plaquette Hamiltonian in operator norm.** For hops `a†_{p k} a_{q k}` between links
meeting `a k, b k` and `b k, c k` (`a k ≠ c k`), closed under reversal, and
`5 |κ| (N + 1) ≤ 2 λ`, the effective Hamiltonian of the direct rotation differs from
`-(2 λ)⁻¹ P V² P` by at most `(125 / 8) v³ / λ²`, with `v = |κ| (N + 1) / 2`. Source:
arXiv:1503.02312, lines 1749–1760 and 1815–1834, where no bound is given. -/
theorem norm_rotatedSector_add_plaquette_le (d : V → ℤ) (N : ℕ) {p q : κ → E} {a b c : κ → V}
    (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {l : ℝ} (hl : 0 < l)
    (hl5 : 5 * Fintype.card κ * (N + 1) ≤ 2 * l) (x : EuclideanSpace ℂ (sector E N)) :
    ‖rotatedSector Λ d N l p q x +
        ((l * 2 : ℝ) : ℂ)⁻¹ • (gaugeInvariant (gaussSector Λ d N)).starProjection
          (hopsSectorL N p q (hopsSectorL N p q
            ((gaugeInvariant (gaussSector Λ d N)).starProjection x)))‖ ≤
      125 / 8 * (Fintype.card κ * (N + 1) / 2) ^ 3 / l ^ 2 * ‖x‖ := by
  have h := DirectRotationFeshbach.norm_effective_add_secondOrder_le (c := 2)
    (N := penaltySectorL Λ d N l) (W := hopsSectorL N p q) (isSymmetric_gaussSector Λ d N) hl
    one_pos (gap_gaussSector Λ d N) two_ne_zero (fun k ↦ shifts_hopSector Λ d N (hpq k))
    (fun k ↦ by rw [sum_sq_shift Λ (hac k) (hp k) (hq k)]; norm_num) rfl rfl
    (isSelfAdjoint_hopsSectorL N σ hσ) (norm_hopsSectorL_le N hpq)
    (by rw [mul_one]; linarith) x
  rwa [mul_one] at h

/-- **The low-energy eigenvalues of the proposal are those of the effective Hamiltonian**: for
`5 |κ| (N + 1) ≤ 2 λ` and `2 |e| < λ`, the multiplicity of `e` for `H_G + V` on the sector is that
of `e` for `H_eff` on the gauge-invariant subspace. No geometry of the hops is used. -/
theorem finrank_eigenspace_rotatedSector (d : V → ℤ) (N : ℕ) {p q : κ → E}
    (hpq : ∀ k, p k ≠ q k) (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {l : ℝ}
    (hl : 0 < l) (hl5 : 5 * Fintype.card κ * (N + 1) ≤ 2 * l) {e : ℝ} (he : 2 * |e| < l) :
    Module.finrank ℂ (Module.End.eigenspace
        (penalty (gaussSector Λ d N) (l : ℂ) + ∑ k, hopSector N (p k) (q k)) (e : ℂ)) =
      Module.finrank ℂ ↥(Module.End.eigenspace
        (rotatedSector Λ d N l p q : EuclideanSpace ℂ (sector E N) →ₗ[ℂ] _) (e : ℂ) ⊓
          gaugeInvariant (gaussSector Λ d N)) := by
  have hG := isSymmetric_gaussSector Λ d N
  have h := DirectRotationFeshbach.finrank_eigenspace (K := gaugeInvariant (gaussSector Λ d N))
    (H₀ := penaltySectorL Λ d N l) (V := hopsSectorL N p q) (Δ := l)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_penalty hG l))
    (fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) hl
    (fun x hx ↦ by
      have h := gap_penalty hG hl.le (gap_gaussSector Λ d N) x hx
      rwa [mul_one] at h)
    (isSelfAdjoint_hopsSectorL N σ hσ) (by linarith [norm_hopsSectorL_le (E := E) N hpq])
    (t := e) (by linarith)
  have h1 : LinearMap.range ((gaugeInvariant (gaussSector Λ d N)).starProjection :
      EuclideanSpace ℂ (sector E N) →ₗ[ℂ] _) = gaugeInvariant (gaussSector Λ d N) :=
    Submodule.range_starProjection _
  rw [h1] at h
  exact h

end PenaltyPlaquette

end LGT
