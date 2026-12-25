/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Feshbach
import LGTLean.Reduction.GaussPenalty

/-!
# The second-order effective Hamiltonian of a Gauss-law penalty, with an error bound

Let `H = H_G + V` with the penalty `H_G = λ Σ_n G_n²` of `LGT.GaussPenalty`, on a complex inner
product space, with symmetric Gauss generators `G_n`, and let `V = Σ_k V_k` be symmetric, every
term shifting the Gauss generators by `δ_k` with `Σ_n δ_{k,n}² = c ≠ 0`. Let the Gauss law be
violated by at least `g > 0` off the gauge-invariant subspace `K`, `Σ_n ‖G_n x‖² ≥ g ‖x‖²` for
`x ⊥ K` (with `g = 1` when the `G_n` commute and have integer eigenvalues, as for the sum Gauss
law of the experiment with integer charges `Δ_n`); then `H_G ≥ λ g` on `Kᗮ`.

`LGT.GaussPenalty.secondOrder_eq` computes the second-order term `-P V (H_G - E₀)⁻¹ V P` as
`-(λ c)⁻¹ P V² P`. Here this term is shown to govern the low-energy spectrum: if `‖V‖ ≤ v` with
`4 v ≤ λ g`, every eigenvalue `e` of `H` with `2 |e| ≤ λ g` lies within `8 v³ / (λ g)²` of an
eigenvalue of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace, and the gauge-invariant
component of its eigenvector is an approximate eigenvector with the same error. This is the
Feshbach–Schur bound of `LGT.Feshbach` with the scalar resolvent `R = (λ c)⁻¹`.

The source states no error bound. The effective Hamiltonian itself is formalized over any vector
space (`LGT.GaussPenalty.first_add_second_apply`); the bound here is on a finite-dimensional inner
product space with `‖V‖ ≤ v`; the bosonic Fock space of `LGT.PenaltyPlaquette`, with unbounded hops,
is covered only after restriction to a sector of fixed atom number
(`LGTLean.Examples.PenaltyPlaquetteSector`); the quantum-rotor approximation `a ≈ √N₀ e^{iθ}` is
proved on states near the condensate occupation (`LGTLean.Examples.PenaltyPlaquetteRotor`). See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760: "an effective
Hamiltonian for the ground sector has been introduced") and `fig:Generation-of-plaquette`
(lines 1815–1834); for the second-order effective Hamiltonian, Bravyi, DiVincenzo and Loss,
Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.GaussPenaltyBound.gaugeInvariant` — the subspace `{ψ | G_n ψ = 0 for every n}`.

## Main results

* `LGT.GaussPenaltyBound.isSymmetric_penalty`, `LGT.GaussPenaltyBound.re_inner_penalty` —
  `H_G` is symmetric and `⟨x, H_G x⟩ = λ Σ_n ‖G_n x‖²`.
* `LGT.GaussPenaltyBound.norm_smul_sub_secondOrder_le` — the gauge-invariant component of an
  eigenvector solves the second-order equation up to `8 v³ / (λ g)²`.
* `LGT.GaussPenaltyBound.exists_hasEigenvalue_secondOrder` — the eigenvalues of `H` near `0`
  are within `8 v³ / (λ g)²` of those of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace.
-/

namespace LGT

namespace GaussPenaltyBound

open GaussPenalty Feshbach Module.End

open scoped InnerProductSpace

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ι : Type*}
  (G : ι → Module.End ℂ M)

/-- The gauge-invariant subspace: `G_n ψ = 0` for every `n`. Source: arXiv:1503.02312,
`eq:HG` (the ground sector of the penalty). -/
def gaugeInvariant : Submodule ℂ M :=
  ⨅ n, LinearMap.ker (G n)

variable {G}

/-- Membership in the gauge-invariant subspace is `LGT.GaussPenalty.IsGaugeInvariant`. -/
theorem mem_gaugeInvariant {x : M} : x ∈ gaugeInvariant G ↔ IsGaugeInvariant G x := by
  simp [gaugeInvariant, Submodule.mem_iInf, IsGaugeInvariant]

variable [Fintype ι]

/-- The penalty `λ Σ_n G_n²` with real `λ` and symmetric `G_n` is symmetric. -/
theorem isSymmetric_penalty (hG : ∀ n, (G n).IsSymmetric) (l : ℝ) :
    (penalty G (l : ℂ)).IsSymmetric := by
  intro x y
  simp only [penalty, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    inner_smul_left, inner_smul_right, sum_inner, inner_sum, Complex.conj_ofReal, hG _ _]

/-- `⟨x, H_G x⟩ = λ Σ_n ‖G_n x‖²`. -/
theorem re_inner_penalty (hG : ∀ n, (G n).IsSymmetric) (l : ℝ) (x : M) :
    RCLike.re ⟪x, penalty G (l : ℂ) x⟫_ℂ = l * ∑ n, ‖G n x‖ ^ 2 := by
  have h : ∀ n, ⟪x, G n (G n x)⟫_ℂ = ((‖G n x‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [← hG n x (G n x), inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [penalty, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    inner_smul_right, inner_sum, h, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rfl

/-- **The gap of the penalty**: if `Σ_n ‖G_n x‖² ≥ g ‖x‖²` off the gauge-invariant subspace,
then `H_G ≥ λ g` there. -/
theorem gap_penalty (hG : ∀ n, (G n).IsSymmetric) {l g : ℝ} (hl : 0 ≤ l)
    (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2) :
    ∀ x ∈ (gaugeInvariant G)ᗮ, l * g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, penalty G (l : ℂ) x⟫_ℂ := by
  intro x hx
  rw [re_inner_penalty hG, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hint x hx) hl

/-- **The scalar resolvent inverts the penalty on `V K`**: for `x` gauge invariant,
`(λ c)⁻¹ V x ⊥ K` and `H_G (λ c)⁻¹ V x = V x`. Source: arXiv:1503.02312, lines 1815–1834 (one
hop violates the Gauss law). -/
theorem resolvent_spec {κ : Type*} [Fintype κ] (hG : ∀ n, (G n).IsSymmetric) {l c : ℝ}
    (hlc : l * c ≠ 0) {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ}
    (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) :
    ∀ x ∈ gaugeInvariant G,
      ((((l * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ M) ((∑ k, V k) x)) ∈ (gaugeInvariant G)ᗮ ∧
        penalty G (l : ℂ) ((((l * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ M) ((∑ k, V k) x)) =
          (∑ k, V k) x := by
  intro x hx
  have hlc' : ((l * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlc
  have hpen := penalty_apply_sum (l : ℂ) (c : ℂ) hV hc (mem_gaugeInvariant.mp hx)
  rw [← Complex.ofReal_mul] at hpen
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, hpen, smul_smul,
    inv_mul_cancel₀ hlc', one_smul, and_true]
  refine Submodule.smul_mem _ _ ?_
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h := isSymmetric_penalty hG l u ((∑ k, V k) x)
  rw [penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hu), inner_zero_left, hpen,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hlc'

/-- **The eigenvalues of `H_G + V` near the gauge-invariant sector are those of the
second-order effective Hamiltonian `-(λ c)⁻¹ P V² P` up to `O(‖V‖³ / λ²)`**: on a
finite-dimensional space, every eigenvalue `e` of `H_G + V` with `2 |e| ≤ λ g` lies within
`8 v³ / (λ g)²` of an eigenvalue of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace.
`LGT.Feshbach.effective_smul_one_apply` writes the effective operator as `-(λ c)⁻¹ P V² P`.
Source: arXiv:1503.02312, lines 1749–1760 (the effective Hamiltonian of the ground sector) and
1815–1834 (second-order processes); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_secondOrder [FiniteDimensional ℂ M] {κ : Type*} [Fintype κ]
    (hG : ∀ n, (G n).IsSymmetric) {l g c v : ℝ} (hl : 0 < l) (hg : 0 < g)
    (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2) (hc0 : c ≠ 0)
    {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ} (hV : ∀ k, Shifts G (V k) (δ k))
    (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) (hVs : (∑ k, V k).IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖(∑ k, V k) x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ l * g) {e : ℝ} (he : 2 * |e| ≤ l * g)
    {ψ : M} (hψ0 : ψ ≠ 0) (hψ : (penalty G (l : ℂ) + ∑ k, V k) ψ = (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue
        (effectiveOn (gaugeInvariant G) (∑ k, V k) (((l * c : ℝ) : ℂ)⁻¹ • 1)) μ ∧
      |e - μ| ≤ 8 * v ^ 3 / (l * g) ^ 2 := by
  have hK : ∀ x ∈ gaugeInvariant G, penalty G (l : ℂ) x = 0 :=
    fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)
  exact exists_hasEigenvalue_effectiveOn (isSymmetric_penalty hG l) hK (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hVs hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) he hψ0 hψ

variable [(gaugeInvariant G).HasOrthogonalProjection]

/-- **The second-order equation holds up to `O(‖V‖³ / λ²)`**: if `H_G + V` has the eigenvector
`ψ` with eigenvalue `z`, `2 ‖z‖ ≤ λ g` and `4 v ≤ λ g`, then `φ = P ψ ≠ 0` and
`‖z φ + (λ c)⁻¹ P V² φ‖ ≤ 8 v³ / (λ g)² ‖φ‖`. Source: arXiv:1503.02312, lines 1749–1760 and
1815–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem norm_smul_sub_secondOrder_le {κ : Type*} [Fintype κ] (hG : ∀ n, (G n).IsSymmetric)
    {l g c v : ℝ} (hl : 0 < l) (hg : 0 < g)
    (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2) (hc0 : c ≠ 0)
    {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ} (hV : ∀ k, Shifts G (V k) (δ k))
    (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) (hv0 : 0 ≤ v) (hv : ∀ x, ‖(∑ k, V k) x‖ ≤ v * ‖x‖)
    (hv4 : 4 * v ≤ l * g) {z : ℂ} (hz : 2 * ‖z‖ ≤ l * g) {ψ : M} (hψ0 : ψ ≠ 0)
    (hψ : (penalty G (l : ℂ) + ∑ k, V k) ψ = z • ψ) :
    (gaugeInvariant G).starProjection ψ ≠ 0 ∧
      ‖z • (gaugeInvariant G).starProjection ψ + ((l * c : ℝ) : ℂ)⁻¹ •
          (gaugeInvariant G).starProjection
            ((∑ k, V k) ((∑ k, V k) ((gaugeInvariant G).starProjection ψ)))‖ ≤
        8 * v ^ 3 / (l * g) ^ 2 * ‖(gaugeInvariant G).starProjection ψ‖ := by
  have hK : ∀ x ∈ gaugeInvariant G, penalty G (l : ℂ) x = 0 :=
    fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)
  obtain ⟨hφ0, hres⟩ := norm_smul_sub_effective_le_cube (isSymmetric_penalty hG l) hK
    (mul_pos hl hg) (gap_penalty hG hl.le hint) hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) hz hψ0 hψ
  refine ⟨hφ0, ?_⟩
  rwa [effective_smul_one_apply, Submodule.starProjection_eq_self_iff.mpr
    ((gaugeInvariant G).starProjection_apply_mem ψ), sub_neg_eq_add] at hres

end GaussPenaltyBound

end LGT
