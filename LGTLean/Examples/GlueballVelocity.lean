/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.GlueballInfiniteDispersion
import LGTLean.Reduction.ComplexDispersion
import LGTLean.Reduction.GroupVelocity

/-!
# The group velocity of the `SU(2)` glueball on the square lattice

Let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)` be the Hamiltonian of pure `SU(2)` gauge theory on
`ℤ²` at strong coupling, `|β| ≤ θ`. The energy of one glueball at momentum `k`, above the vacuum,
is a function `F(k)` (`IsLinkBasis.IsInfiniteDispersion`), the limit of the corresponding energies
on the tori of side `L`. Through second order its dependence on `k` is `-2 h (cos k_1 + cos k_2)`,
with `h = (2 Re β)² / (21 a)` (`glueballHopping`).

This file shows that the group velocity satisfies, uniformly in real `k`,

    |∂F/∂k_j - 2 h sin k_j| ≤ C θ³ / a²,

and that its root mean square over the momenta differs from `√2 h` by at most the same bound.

The derivative is controlled by the holomorphic extension of `F` to a complex strip, on which the
finite-volume functions are close to their second-order part up to a constant depending on `L`.
The constant cancels in differences.

## Main definitions

* `LGT.YangMills.HasGlueballVelocity`: the two estimates, and the corresponding one in the strip.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.dispersion_and_velocity`.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- With `h = glueballHopping β a` and `ε = dispersionConstant K / 8 · θ³ / a²`, for each direction
`j` the function `Re F` has a bounded partial derivative `v` with `|v - 2 h sin k_j| ≤ ε`. The root
mean square `s` of `v` over the momenta satisfies `|s - √2 h| ≤ ε`. The variation of `Re F` along
`k_j` in a complex strip is that of `-2 h cos k_j` up to `ε / 16` (`HasCosineShift`). -/
def HasGlueballVelocity (F : (Fin 2 → ℂ) → ℂ) (β : ℂ) (a θ K : ℝ) : Prop :=
  ∀ j : Fin 2, ∃ (v : UnitAddTorus (Fin 2) → ℝ) (s : ℝ),
    IsGroupVelocity (fun t ↦ (F fun i ↦ physicalMomentum t i).re) j v ∧
    (∀ t, |v t - 2 * glueballHopping β a * Real.sin (physicalMomentum t j)| ≤
      dispersionConstant K / 8 * (θ ^ 3 / a ^ 2)) ∧
    0 ≤ s ∧ s ^ 2 = (∫ t, v t ^ 2 ∂momentumMeasure 2) ∧
      |s - Real.sqrt 2 * glueballHopping β a| ≤ dispersionConstant K / 8 * (θ ^ 3 / a ^ 2) ∧
      HasCosineShift (fun t ↦ (F fun i ↦ physicalMomentum t i).re) j (glueballHopping β a)
        (dispersionConstant K / 8 * (θ ^ 3 / a ^ 2) / 16)

variable {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {β : ℂ} {a θ K g : ℝ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b
    (fun k ↦ C k.1) o c}

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- Let `M(k)` be the matrix of the first band of `SU(2)` in infinite volume for `D = 2`, and
suppose that the tori of side `L ≥ 5` have bands with the same constants. Then the entry of `M(k)`
is the dispersion relation of one glueball, and its group velocity satisfies the bounds of
`HasGlueballVelocity`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.dispersion_and_velocity
    {M : (Fin 2 → ℂ) → Matrix (Plane 2) (Plane 2) ℂ}
    (hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g (blochConstant K 2) M)
    (ha : 0 < a) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    hb.IsInfiniteDispersion β a θ K g (dispersionConstant K)
        (fun k ↦ M k squareDirections squareDirections) ∧
      HasGlueballVelocity (fun k ↦ M k squareDirections squareDirections) β a θ K := by
  classical
  have hF := hM.isInfiniteDispersion ha hK hθ hband
  refine ⟨hF, ?_⟩
  let F := fun k ↦ M k squareDirections squareDirections
  have hD : 0 ≤ distanceSum 2 (1 / 8) := tsum_nonneg fun r ↦ by positivity
  have hh : 0 ≤ glueballHopping β a := by rw [glueballHopping]; positivity
  let C₀ := K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2)
  have hC : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC' : dispersionConstant K / 8 * (θ ^ 3 / a ^ 2) = 32 * C₀ := by
    rw [dispersionConstant]
    dsimp only [C₀]
    ring
  unfold HasGlueballVelocity
  rw [hC']
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  let e := fun i k ↦ glueballEnergy (t i) k - (E i 0 : ℂ)
  let b₀ := fun i ↦ (bandCentre (t i) : ℂ) - E i 0
  have hP : Tendsto (fun i : ℕ ↦ i + 5) atTop atTop := tendsto_add_atTop_nat 5
  have hlim : ∀ δ > 0, ∀ᶠ i in atTop, ∀ k ∈ momentumStrip (1 / 16), IsTorusMomentum (i + 5) k →
      ‖e i k - F k‖ ≤ δ := by
    intro δ hδ
    obtain ⟨L₀, H⟩ := hF.limit δ hδ
    exact (eventually_ge_atTop L₀).mono fun i hi k hk hk' ↦
      H (by omega) (by omega) (h i) k hk hk'
  have hb (i) (k : Fin 2 → ℂ) (hk : ∑ j, |(k j).im| ≤ 1 / 8) :
      ‖e i k - (b₀ i - 2 * glueballHopping β a *
        (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤ C₀ := by
    refine le_trans (le_of_eq ?_) ((h i).norm_glueballEnergy_sub_le (by omega) hK hθ hk)
    dsimp only [e, b₀]
    congr 1
    ring
  have ht (k : Fin 2 → ℝ) : ∃ p : ℕ → Fin 2 → ℝ, Tendsto p atTop (𝓝 k) ∧
      Tendsto (fun i ↦ e i fun j ↦ p i j) atTop (𝓝 (F fun j ↦ k j)) := by
    obtain ⟨k', -, hk, he⟩ := exists_tendsto_of_uniform hP hF.differentiableOn hlim k
    exact ⟨k', hk, he⟩
  have hd : ∀ i, Differentiable ℂ (e i) := fun i ↦ differentiable_glueballEnergy.sub_const _
  intro j
  obtain ⟨v, s, hv, he, hs, hs', herr⟩ := exists_groupVelocity
    (fun k ↦ hF.differentiableOn.differentiableAt
      ((isOpen_momentumStrip _).mem_nhds (ofReal_mem_momentumStrip k))) hF.periodic hh
    (by positivity) (hoppingRemainder_le_of_limit hd hC hb ht) j
  refine ⟨v, s, hv, he, hs, hs', herr, ?_⟩
  rw [show 32 * C₀ / 16 = 2 * C₀ by ring]
  exact hasCosineShift_of_limit hd hC hb ht hF.differentiableOn hF.periodic
    hF.im_eq_zero hF.norm_sub_le j

end LGT.YangMills

end
