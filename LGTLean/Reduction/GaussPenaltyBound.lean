/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.SecondOrderEigenvalues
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
`4 v ≤ λ g`, the eigenvalues of `H` in the window `2 |e| ≤ λ g` are, with multiplicity, within
`2 v³ / (λ g)²` of those of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace. This is the
second-order comparison of `LGT.Feshbach` with the scalar resolvent `R = (λ c)⁻¹`; the gap and the
resolvent are all it takes from the penalty.

**Scope restriction (bounded perturbation):** the perturbation has `‖V‖ ≤ v`, and the eigenvalues,
as opposed to the min–max levels, are those of a finite-dimensional space; the bosonic Fock space of
`LGT.PenaltyPlaquette`, with unbounded hops, is covered only after restriction to a sector of
fixed atom number (`LGTLean.Examples.PenaltyPlaquetteSector`); the quantum-rotor approximation
`a ≈ √N₀ e^{iθ}` is proved on states near the condensate occupation
(`LGTLean.Examples.PenaltyPlaquetteRotor`). See `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760: "an effective
Hamiltonian for the ground sector has been introduced") and `fig:Generation-of-plaquette`
(lines 1815–1834). The method is the Feshbach–Schur one; see `LGTLean.Net.Feshbach.SecondOrder`.

## Main definitions

* `LGT.GaussPenaltyBound.gaugeInvariant` — the subspace `{ψ | G_n ψ = 0 for every n}`.

## Main results

* `LGT.GaussPenaltyBound.isSymmetric_penalty`, `LGT.GaussPenaltyBound.re_inner_penalty` —
  `H_G` is symmetric and `⟨x, H_G x⟩ = λ Σ_n ‖G_n x‖²`.
* `LGT.GaussPenaltyBound.gap_penalty`, `LGT.GaussPenaltyBound.resolvent_spec` — the gap
  `λ g` and the scalar resolvent.
* `LGT.GaussPenaltyBound.norm_smul_sub_secondOrder_le` — the gauge-invariant component of an
  eigenvector solves the second-order equation up to `4 v³ / (λ g)²`, in any dimension.
* `LGT.GaussPenaltyBound.abs_level_sub_level_secondOrder_le` — the min–max levels of `H` below
  the dimension of `K` are within `2 v³ / (λ g)²` of those of `-(λ c)⁻¹ P V² P`, in any dimension.
* `LGT.GaussPenaltyBound.exists_hasEigenvalue_secondOrder` and its converse — the eigenvalues of
  `H` near `0` and those of `-(λ c)⁻¹ P V² P` are within `2 v³ / (λ g)²` of each other.
* `LGT.GaussPenaltyBound.card_window` — the window holds `dim K` eigenvalues.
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
  simp only [penalty, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    inner_smul_left, inner_smul_right, sum_inner, inner_sum, Complex.conj_ofReal, hG _ _]

/-- `⟨x, H_G x⟩ = λ Σ_n ‖G_n x‖²`. -/
theorem re_inner_penalty (hG : ∀ n, (G n).IsSymmetric) (l : ℝ) (x : M) :
    RCLike.re ⟪x, penalty G (l : ℂ) x⟫_ℂ = l * ∑ n, ‖G n x‖ ^ 2 := by
  have h : ∀ n, ⟪x, G n (G n x)⟫_ℂ = ((‖G n x‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [← hG n x (G n x), inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [penalty, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp,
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
  simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, hpen, smul_smul,
    inv_mul_cancel₀ hlc', one_smul, and_true]
  refine Submodule.smul_mem _ _ ?_
  rw [Submodule.mem_orthogonal]
  intro u hu
  have h := isSymmetric_penalty hG l u ((∑ k, V k) x)
  rw [penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hu), inner_zero_left, hpen,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hlc'

variable {κ : Type*} [Fintype κ] {l g c v : ℝ} {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ}
  (hG : ∀ n, (G n).IsSymmetric) (hl : 0 < l) (hg : 0 < g)
  (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2) (hc0 : c ≠ 0)
  (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) (hv0 : 0 ≤ v)
  (hv : ∀ x, ‖(∑ k, V k) x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ l * g)
include hG hl hg hint hc0 hV hc hv0 hv hv4

/-- **The second-order equation holds up to `O(‖V‖³ / λ²)`**: if `H_G + V` has the eigenvector
`ψ` with eigenvalue `z`, `2 ‖z‖ ≤ λ g` and `4 v ≤ λ g`, then `φ = P ψ ≠ 0` and
`‖z φ + (λ c)⁻¹ P V² φ‖ ≤ 4 v³ / (λ g)² ‖φ‖`. -/
theorem norm_smul_sub_secondOrder_le [(gaugeInvariant G).HasOrthogonalProjection] {z : ℂ}
    (hz : 2 * ‖z‖ ≤ l * g) {ψ : M} (hψ0 : ψ ≠ 0)
    (hψ : (penalty G (l : ℂ) + ∑ k, V k) ψ = z • ψ) :
    (gaugeInvariant G).starProjection ψ ≠ 0 ∧
      ‖z • (gaugeInvariant G).starProjection ψ + ((l * c : ℝ) : ℂ)⁻¹ •
          (gaugeInvariant G).starProjection
            ((∑ k, V k) ((∑ k, V k) ((gaugeInvariant G).starProjection ψ)))‖ ≤
        4 * v ^ 3 / (l * g) ^ 2 * ‖(gaugeInvariant G).starProjection ψ‖ := by
  obtain ⟨hφ0, hres⟩ := norm_smul_sub_effective_le_cube (isSymmetric_penalty hG l)
    (fun _ hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx))
    (mul_pos hl hg) (gap_penalty hG hl.le hint) hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) hz hψ0 hψ
  refine ⟨hφ0, ?_⟩
  rwa [effective_smul_one_apply, Submodule.starProjection_eq_self_iff.mpr
    ((gaugeInvariant G).starProjection_apply_mem ψ), sub_neg_eq_add] at hres

variable (hVs : (∑ k, V k).IsSymmetric)
include hVs

/-- **The low spectrum of `H_G + V` in every dimension**: the min–max levels of `H_G + V` below
the dimension of the gauge-invariant subspace `K` are those of `-(λ c)⁻¹ P V² P` on `K` up to
`2 v³ / (λ g)²`. Neither the Hilbert space nor `K` is assumed finite-dimensional. -/
theorem abs_level_sub_level_secondOrder_le [(gaugeInvariant G).HasOrthogonalProjection] {k : ℕ}
    (hk : ∃ W : Submodule ℂ (gaugeInvariant G), k < Module.finrank ℂ W) :
    |level (penalty G (l : ℂ) + ∑ k, V k) k -
        level (effectiveOn (gaugeInvariant G) (∑ k, V k) (((l * c : ℝ) : ℂ)⁻¹ • 1)) k| ≤
      2 * v ^ 3 / (l * g) ^ 2 :=
  abs_level_sub_level_effectiveOn_le (isSymmetric_penalty hG l)
    (fun _ hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hVs hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) hk

variable [FiniteDimensional ℂ M]

/-- **The eigenvalues of `H_G + V` near the gauge-invariant sector are those of the
second-order effective Hamiltonian `-(λ c)⁻¹ P V² P` up to `O(‖V‖³ / λ²)`**: on a
finite-dimensional space, every eigenvalue `e` of `H_G + V` with `2 |e| ≤ λ g` lies within
`2 v³ / (λ g)²` of an eigenvalue of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace.
`LGT.Feshbach.effective_smul_one_apply` writes the effective operator as `-(λ c)⁻¹ P V² P`. -/
theorem exists_hasEigenvalue_secondOrder {e : ℝ} (he : 2 * |e| ≤ l * g)
    (hψ : HasEigenvalue (penalty G (l : ℂ) + ∑ k, V k) e) :
    ∃ μ : ℝ, HasEigenvalue
        (effectiveOn (gaugeInvariant G) (∑ k, V k) (((l * c : ℝ) : ℂ)⁻¹ • 1)) μ ∧
      |e - μ| ≤ 2 * v ^ 3 / (l * g) ^ 2 :=
  exists_hasEigenvalue_effectiveOn (isSymmetric_penalty hG l)
    (fun _ hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hVs hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) he hψ

/-- **The converse**: every eigenvalue of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace is
within `2 v³ / (λ g)²` of an eigenvalue `e` of `H_G + V` with `2 |e| ≤ λ g`. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_secondOrder {μ : ℝ} (hμ : HasEigenvalue
      (effectiveOn (gaugeInvariant G) (∑ k, V k) (((l * c : ℝ) : ℂ)⁻¹ • 1)) μ) :
    ∃ e : ℝ, HasEigenvalue (penalty G (l : ℂ) + ∑ k, V k) e ∧ 2 * |e| ≤ l * g ∧
      |e - μ| ≤ 2 * v ^ 3 / (l * g) ^ 2 :=
  exists_hasEigenvalue_of_hasEigenvalue_effectiveOn (isSymmetric_penalty hG l)
    (fun _ hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hVs hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) hμ

omit hv0 in
/-- **The window `2 |e| ≤ λ g` holds as many eigenvalues of `H_G + V`, with multiplicity, as the
dimension of the gauge-invariant subspace.** -/
theorem card_window {n : ℕ} (hn : Module.finrank ℂ M = n) :
    (Finset.univ.filter fun i ↦ 2 * |((isSymmetric_penalty hG l).add hVs).eigenvalues hn i| ≤
      l * g).card = Module.finrank ℂ (gaugeInvariant G) :=
  card_two_mul_abs_eigenvalues_le (isSymmetric_penalty hG l)
    (fun _ hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hVs hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) hn

end GaussPenaltyBound

end LGT
