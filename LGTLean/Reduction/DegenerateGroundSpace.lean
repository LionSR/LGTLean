/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SuperpositionEntropy
import LGTLean.Reduction.BoxEntropy
import LGTLean.Reduction.GroundStateTransform

/-!
# Several nearly degenerate ground states

`LGT.FluxTail.IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ`: the vectors `Ψ_j` are orthonormal
eigenvectors of `H = d + T` in `K` with energies in `[E₀, E₀ + δ]`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²`
for the finitely supported `y` in `K` that are orthogonal to all `Ψ_j`. For one vector this is
`LGT.FluxTail.IsGappedGroundStateOn`. It is what one expects if a discrete symmetry is broken: the
splitting `δ` goes to zero with the size of the system, and `Δ` does not.

* `LGT.FluxTail.IsGappedGroundSpaceOn.isGappedGroundStateOn_inf`: **if the `Ψ_j` lie in different
  sectors, each of them has the gap `Δ - δ` in its sector.**
* `LGT.BoxEntropy.configEntropy_sum_smul_le`: `S(∑_j z_j Ψ_j) ≤ ∑_j S(Ψ_j) + q log q` for the
  entropy of a set of sites, with the number `q` of the vectors.

So an area law from a gap in one sector gives an area law for all states in the span of the `Ψ_j`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace FluxTail

variable {X J : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ}
  {E₀ δ Δ : ℝ} {K : Submodule ℂ ℓ²(X, ℂ)}

/-- **A gap above several nearly degenerate states**, on the subspace `K`: the `Ψ_j` are orthonormal
eigenvectors of `H = d + T` in `K` with energies between `E₀` and `E₀ + δ`, and every finitely
supported vector of `K` that is orthogonal to all of them has an energy of at least `E₀ + Δ`. -/
structure IsGappedGroundSpaceOn (K : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ψ : J → ℓ²(X, ℂ)) (E : J → ℝ) (E₀ δ Δ : ℝ) : Prop where
  /-- The vectors lie in the subspace. -/
  mem : ∀ j, Ψ j ∈ K
  /-- The vectors are orthonormal. -/
  orthonormal : Orthonormal ℂ Ψ
  /-- The eigenvalue equations. -/
  eigen : ∀ j x, d x * Ψ j x + T (Ψ j) x = E j * Ψ j x
  /-- The energies are at least `E₀`. -/
  le_energy : ∀ j, E₀ ≤ E j
  /-- The energies are at most `E₀ + δ`. -/
  energy_le : ∀ j, E j ≤ E₀ + δ
  /-- The gap above all of them. -/
  gap : ∀ y ∈ K, (Function.support y).Finite → (∀ j, ⟪Ψ j, y⟫_ℂ = 0) →
    (E₀ + Δ) * ‖y‖ ^ 2 ≤ ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re

/-- **The gap in a sector.** Let `S` be a subspace that contains `Ψ_j` and is orthogonal to the
other low states, for example a sector of a symmetry that contains only one of them. Then `Ψ_j` is a
ground state on the states of `K` in `S`, with the gap `Δ - δ`. -/
theorem IsGappedGroundSpaceOn.isGappedGroundStateOn_inf
    (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) {S : Submodule ℂ ℓ²(X, ℂ)} {j : J} (hj : Ψ j ∈ S)
    (hS : ∀ i ≠ j, ∀ y ∈ S, ⟪Ψ i, y⟫_ℂ = 0) :
    IsGappedGroundStateOn (K ⊓ S) d T (Ψ j) (E j) (Δ - δ) where
  mem := ⟨h.mem j, hj⟩
  norm_eq_one := h.orthonormal.1 j
  eigen := h.eigen j
  gap y hy hfin h0 := by
    refine le_trans ?_ (h.gap y hy.1 hfin fun i ↦ ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith [h.energy_le j]
    · rcases eq_or_ne i j with rfl | hij
      · exact h0
      · exact hS i hij y hy.2

end FluxTail

namespace BoxEntropy

variable {𝔼 κ J : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype J] [Nonempty J]

omit [Fintype 𝔼] in
/-- The finite sections of the coefficients of a vector of norm at most one have norm at most
one. -/
theorem sum_norm_sq_splitMatrix_prod_le {Ω : ℓ²(𝔼 → κ, ℂ)} (hΩ : ‖Ω‖ ≤ 1) (B : Finset 𝔼)
    (s : Finset (({e // e ∈ B} → κ) × ({e // e ∉ B} → κ))) :
    ∑ p ∈ s, ‖splitMatrix Ω B p.1 p.2‖ ^ 2 ≤ 1 := by
  let g : ({e // e ∈ B} → κ) × ({e // e ∉ B} → κ) ↪ (𝔼 → κ) :=
    ((Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ ↦ κ).symm).toEmbedding
  have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) Ω (s.map g)
  rw [Finset.sum_map] at h1
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
  exact h1.trans (pow_le_one₀ (norm_nonneg _) hΩ)

/-- **The entropy of a set of sites in a superposition** of `q` vectors of norm at most one, with
any number of states at a site: `S(∑_j z_j Ψ_j) ≤ ∑_j S(Ψ_j) + q log q`. -/
theorem configEntropy_sum_smul_le {z : J → ℂ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ 1)
    {Ψ : J → ℓ²(𝔼 → κ, ℂ)} (hΨ : ∀ j, ‖Ψ j‖ ≤ 1) (B : Finset 𝔼) :
    configEntropy (∑ j, z j • Ψ j) B ≤ ∑ j, configEntropy (Ψ j) B +
      ENNReal.ofReal (Fintype.card J * Real.log (Fintype.card J)) := by
  have h1 := SiteEntropy.entanglementEntropy_sum_smul_le hz (fun j ↦ splitMatrix (Ψ j) B)
    fun j s ↦ sum_norm_sq_splitMatrix_prod_le (hΨ j) B s
  refine le_of_eq_of_le ?_ h1
  rw [configEntropy]
  congr 1
  funext a b
  simp only [splitMatrix, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

end BoxEntropy

end LGT

end
