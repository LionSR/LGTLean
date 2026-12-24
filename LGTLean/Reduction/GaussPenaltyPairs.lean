/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.SecondOrderEigenvalues
import LGTLean.Reduction.GaussPenaltyBound
import LGTLean.Reduction.WeylPerturbation

/-!
# The second-order Hamiltonian of a Gauss-law penalty as a sum over pairs, with a diagonal term

For the Hamiltonian `H = λ Σ_n G_n² + D + V` with a Gauss-law penalty (`LGT.GaussPenalty`), where
the terms `V_k` of `V = Σ_k V_k` shift the generators, `G_n V_k = V_k (G_n + δ_{k,n})` with the
same `Σ_n δ_{k,n}² = c ≠ 0`, this file proves two general statements.

* On the gauge-invariant subspace the second-order term is a sum over the pairs that restore the
  Gauss law: `P V² φ = Σ_{δ_k + δ_l = 0} V_k V_l φ`.
* Let the generators be symmetric with the gap `Σ_n ‖G_n x‖² ≥ g ‖x‖²` off the gauge-invariant
  subspace `K`, let `D`, an electric energy or a mass term, be symmetric, commute with the
  generators and satisfy `0 ≤ D ≤ d`, and let `‖V‖ ≤ v` with `4 v ≤ λ g`. Then the low eigenvalues
  of `H`, with multiplicity, are those `μ_j` of `T = D - (λ c)⁻¹ P V² P` on `K` up to
  `2 v³ / (λ g)² + 2 v² / (λ g)² (μ_j + v² / (λ g)) + d v² / (λ c)²`.

The space is any finite-dimensional complex inner product space: links with any truncation, and
matter, are included. The second statement is `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_add_le`
for the penalty, with the relative bound of `D` replaced by its norm.

Source: the second-order calculation with a Gauss-law constraint in Zohar, Cirac and Reznik,
arXiv:1204.6574, lines 176–202, and arXiv:1208.4299, lines 125–145; Bravyi, DiVincenzo and Loss,
Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.GaussPenaltyBound.effectiveWith` — `D - (λ c)⁻¹ P V² P` on the gauge-invariant subspace.

## Main results

* `LGT.GaussPenaltyBound.starProjection_sum_sum_apply` — **the second-order term is the sum over
  the pairs that restore the Gauss law**.
* `LGT.GaussPenaltyBound.abs_eigenvalues_penalty_add_sub_le` — **the error of the second-order
  Hamiltonian**, with multiplicity.
* `LGT.GaussPenaltyBound.exists_hasEigenvalue_effectiveWith` — every low eigenvalue of `H` is
  close to one of `T`.
-/

namespace LGT

namespace GaussPenaltyBound

open GaussPenalty Feshbach Module.End

open scoped InnerProductSpace

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ι : Type*}
  {G : ι → Module.End ℂ M}

/-- An eigenvector of a symmetric generator with a nonzero eigenvalue is orthogonal to the
gauge-invariant subspace. -/
theorem mem_orthogonal_of_apply_eq_smul (hG : ∀ n, (G n).IsSymmetric) {x : M} {n : ι} {z : ℂ}
    (hz : z ≠ 0) (hx : G n x = z • x) : x ∈ (gaugeInvariant G)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  have h : ⟪y, G n x⟫_ℂ = 0 := by
    rw [← hG n, mem_gaugeInvariant.mp hy n, inner_zero_left]
  rw [hx, inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left hz

section Projection

variable [(gaugeInvariant G).HasOrthogonalProjection]

/-- An operator that shifts the generators by `δ ≠ 0` maps gauge-invariant vectors to vectors with
gauge-invariant component zero. -/
theorem starProjection_apply_eq_zero (hG : ∀ n, (G n).IsSymmetric) {W : Module.End ℂ M}
    {δ : ι → ℂ} (hW : Shifts G W δ) (hδ : δ ≠ 0) {x : M} (hx : x ∈ gaugeInvariant G) :
    (gaugeInvariant G).starProjection (W x) = 0 := by
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hδ
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr (mem_orthogonal_of_apply_eq_smul hG hn
    (gauss_apply_of_shifts hW (mem_gaugeInvariant.mp hx) n))

/-- An operator that commutes with the generators maps gauge-invariant vectors to
gauge-invariant vectors. -/
theorem starProjection_apply_eq_self {W : Module.End ℂ M} (hW : Shifts G W 0) {x : M}
    (hx : x ∈ gaugeInvariant G) : (gaugeInvariant G).starProjection (W x) = W x :=
  Submodule.starProjection_eq_self_iff.mpr (mem_gaugeInvariant.mpr fun n ↦ by
    rw [gauss_apply_of_shifts hW (mem_gaugeInvariant.mp hx) n, Pi.zero_apply, zero_smul])

open scoped Classical in
/-- **The second-order term is the sum over the pairs that restore the Gauss law**: if `V_k`
shifts the generators by `δ_k`, then `P V V φ = Σ_{δ_k + δ_l = 0} V_k V_l φ` for gauge-invariant
`φ`. Source: arXiv:1204.6574, lines 176–184. -/
theorem starProjection_sum_sum_apply (hG : ∀ n, (G n).IsSymmetric) {κ : Type*} [Fintype κ]
    {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ} (hV : ∀ k, Shifts G (V k) (δ k)) {x : M}
    (hx : x ∈ gaugeInvariant G) :
    (gaugeInvariant G).starProjection ((∑ k, V k) ((∑ k, V k) x)) =
      ∑ k, ∑ l, if δ k + δ l = 0 then V k (V l x) else 0 := by
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with h
  · exact starProjection_apply_eq_self (W := V k * V l) (h ▸ (hV k).mul (hV l)) hx
  · exact starProjection_apply_eq_zero hG ((hV k).mul (hV l)) h hx

end Projection

/-! ### The spectrum with a diagonal term -/

section Spectrum

/-- An operator that commutes with the generators maps the gauge-invariant subspace into
itself. -/
theorem apply_mem_gaugeInvariant {D : Module.End ℂ M} (hDG : ∀ n, Commute (G n) D) {x : M}
    (hx : x ∈ gaugeInvariant G) : D x ∈ gaugeInvariant G :=
  mem_gaugeInvariant.mpr fun n ↦ by
    rw [← mul_apply_eq_comp, (hDG n).eq, mul_apply_eq_comp, mem_gaugeInvariant.mp hx n,
      map_zero]

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- **The effective Hamiltonian** `D - (λ c)⁻¹ P V² P` on the gauge-invariant subspace. Source:
arXiv:1204.6574, lines 180–200 (`H_E` at first order, `H_B` and `H_B'` at second order). -/
noncomputable def effectiveWith [(gaugeInvariant G).HasOrthogonalProjection] (D : Module.End ℂ M)
    (hDG : ∀ n, Commute (G n) D) (W : Module.End ℂ M) (l c : ℝ) :
    Module.End ℂ (gaugeInvariant G) :=
  effectiveOn (gaugeInvariant G) W (((l * c : ℝ) : ℂ)⁻¹ • 1) +
    D.restrict fun _ hx ↦ apply_mem_gaugeInvariant hDG hx

omit [Fintype ι] in
theorem coe_effectiveWith_apply [(gaugeInvariant G).HasOrthogonalProjection]
    (D : Module.End ℂ M) (hDG : ∀ n, Commute (G n) D) (W : Module.End ℂ M) (l c : ℝ)
    (φ : gaugeInvariant G) :
    (effectiveWith D hDG W l c φ : M) =
      effective (gaugeInvariant G) W (((l * c : ℝ) : ℂ)⁻¹ • 1) φ + D φ :=
  rfl

omit [Fintype ι] in
/-- **The effective Hamiltonian as a sum over pairs**:
`T φ = D φ - (λ c)⁻¹ Σ_{δ_k + δ_l = 0} V_k V_l φ`. -/
theorem coe_effectiveWith_sum_apply [(gaugeInvariant G).HasOrthogonalProjection]
    [DecidableEq (ι → ℂ)] (hG : ∀ n, (G n).IsSymmetric) (D : Module.End ℂ M)
    (hDG : ∀ n, Commute (G n) D) {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ}
    (hV : ∀ k, Shifts G (V k) (δ k)) (l c : ℝ) (φ : gaugeInvariant G) :
    (effectiveWith D hDG (∑ k, V k) l c φ : M) =
      D φ - ((l * c : ℝ) : ℂ)⁻¹ • ∑ k, ∑ j, if δ k + δ j = 0 then V k (V j φ) else 0 := by
  classical
  rw [coe_effectiveWith_apply, effective_apply, Submodule.starProjection_eq_self_iff.mpr φ.property,
    LinearMap.smul_apply, one_apply_eq_self, map_smul, map_smul,
    starProjection_sum_sum_apply hG hV φ.property, neg_add_eq_sub]
  congr 3
  funext k
  congr 1
  funext j
  congr

omit [Fintype ι] in
theorem isSymmetric_effectiveWith [(gaugeInvariant G).HasOrthogonalProjection]
    {D : Module.End ℂ M} (hD : D.IsSymmetric) (hDG : ∀ n, Commute (G n) D) {W : Module.End ℂ M}
    (hW : W.IsSymmetric) (l c : ℝ) : (effectiveWith D hDG W l c).IsSymmetric :=
  (isSymmetric_effectiveOn_smul_one hW (by rw [map_inv₀, Complex.conj_ofReal])).add
    (hD.restrict_invariant _)

variable {V : κ → Module.End ℂ M} {δ : κ → ι → ℂ} {D : Module.End ℂ M}
  {l g c v d : ℝ}

/-- The relative bound of a bounded diagonal term. -/
private theorem re_inner_resolvent_le (hd : ∀ x, RCLike.re ⟪x, D x⟫_ℂ ≤ d * ‖x‖ ^ 2)
    (hd0 : 0 ≤ d) (hv : ∀ x, ‖(∑ k, V k) x‖ ≤ v * ‖x‖) (x : M) :
    RCLike.re ⟪(((l * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ M) ((∑ k, V k) x),
        D ((((l * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ M) ((∑ k, V k) x))⟫_ℂ ≤
      0 * RCLike.re ⟪x, D x⟫_ℂ + d * v ^ 2 / (l * c) ^ 2 * ‖x‖ ^ 2 := by
  refine (hd _).trans ?_
  rw [zero_mul, zero_add, LinearMap.smul_apply, one_apply_eq_self, norm_smul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  have h2 : ‖(∑ k, V k) x‖ ^ 2 ≤ v ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
  calc d * (((l * c) ^ 2)⁻¹ * ‖(∑ k, V k) x‖ ^ 2)
      ≤ d * (((l * c) ^ 2)⁻¹ * (v ^ 2 * ‖x‖ ^ 2)) := by gcongr
    _ = d * v ^ 2 / (l * c) ^ 2 * ‖x‖ ^ 2 := by ring

variable [FiniteDimensional ℂ M]

/-- **The second-order Hamiltonian of a Gauss-law penalty, with its error and multiplicity.** Let
`H = λ Σ_n G_n² + D + Σ_k V_k` with symmetric generators of gap `g`, terms `V_k` that shift them by
`δ_k` with `Σ_n δ_{k,n}² = c ≠ 0`, `‖Σ_k V_k‖ ≤ v`, `4 v ≤ λ g`, and a symmetric `D` that commutes
with the generators, `0 ≤ D ≤ d`. Sorting decreasingly, if the `j`-th eigenvalue `μ_j` of
`D - (λ c)⁻¹ P V² P` satisfies `2 (μ_j + v) ≤ λ g`, the `(n - m + j)`-th eigenvalue of `H` is
within `2 v³ / (λ g)² + 2 v² / (λ g)² (μ_j + v² / (λ g)) + d v² / (λ c)²` of it. Source:
arXiv:1204.6574, lines 176–202; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_penalty_add_sub_le (hG : ∀ n, (G n).IsSymmetric) (hl : 0 < l)
    (hg : 0 < g) (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2)
    (hc0 : c ≠ 0) (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ))
    (hVs : (∑ k, V k).IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖(∑ k, V k) x‖ ≤ v * ‖x‖)
    (hv4 : 4 * v ≤ l * g) (hD : D.IsSymmetric) (hDG : ∀ n, Commute (G n) D)
    (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hd : ∀ x, RCLike.re ⟪x, D x⟫_ℂ ≤ d * ‖x‖ ^ 2)
    (hd0 : 0 ≤ d) {n m : ℕ} (hn : Module.finrank ℂ M = n)
    (hm : Module.finrank ℂ (gaugeInvariant G) = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j)
    (hμ : 2 * ((isSymmetric_effectiveWith hD hDG hVs l c).eigenvalues hm j + v) ≤ l * g) :
    |(((isSymmetric_penalty hG l).add hD).add hVs).eigenvalues hn i -
        (isSymmetric_effectiveWith hD hDG hVs l c).eigenvalues hm j| ≤
      2 * v ^ 3 / (l * g) ^ 2 + 2 * v ^ 2 / (l * g) ^ 2 *
        ((isSymmetric_effectiveWith hD hDG hVs l c).eigenvalues hm j + v ^ 2 / (l * g)) +
        d * v ^ 2 / (l * c) ^ 2 := by
  have h := abs_eigenvalues_sub_eigenvalues_add_le (isSymmetric_penalty hG l)
    (fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hD (fun x hx ↦ apply_mem_gaugeInvariant hDG hx) hD0 hVs hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) le_rfl (by positivity)
    (fun x _ ↦ re_inner_resolvent_le hd hd0 hv x) (isSymmetric_effectiveWith hD hDG hVs l c)
    (coe_effectiveWith_apply D hDG _ l c) hn hm hij hμ
  rwa [add_zero] at h

/-- **Every low eigenvalue is close to one of the effective Hamiltonian**: under the hypotheses of
`LGT.GaussPenaltyBound.abs_eigenvalues_penalty_add_sub_le`, an eigenvalue
`e < λ g / 2 - v - v² / (λ g)` of `H` is within the same error of an eigenvalue `μ` of
`D - (λ c)⁻¹ P V² P`. Source: arXiv:1204.6574, lines 176–202. -/
theorem exists_hasEigenvalue_effectiveWith (hG : ∀ n, (G n).IsSymmetric) (hl : 0 < l)
    (hg : 0 < g) (hint : ∀ x ∈ (gaugeInvariant G)ᗮ, g * ‖x‖ ^ 2 ≤ ∑ n, ‖G n x‖ ^ 2)
    (hc0 : c ≠ 0) (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ))
    (hVs : (∑ k, V k).IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖(∑ k, V k) x‖ ≤ v * ‖x‖)
    (hv4 : 4 * v ≤ l * g) (hD : D.IsSymmetric) (hDG : ∀ n, Commute (G n) D)
    (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hd : ∀ x, RCLike.re ⟪x, D x⟫_ℂ ≤ d * ‖x‖ ^ 2)
    (hd0 : 0 ≤ d) {e : ℝ} (he : HasEigenvalue (penalty G (l : ℂ) + D + ∑ k, V k) e)
    (hel : e < l * g / 2 - v - v ^ 2 / (l * g)) :
    ∃ μ : ℝ, HasEigenvalue (effectiveWith D hDG (∑ k, V k) l c) μ ∧ 2 * (μ + v) ≤ l * g ∧
      |e - μ| ≤ 2 * v ^ 3 / (l * g) ^ 2 + 2 * v ^ 2 / (l * g) ^ 2 * (μ + v ^ 2 / (l * g)) +
        d * v ^ 2 / (l * c) ^ 2 := by
  have h := exists_hasEigenvalue_add_of_hasEigenvalue (isSymmetric_penalty hG l)
    (fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)) (mul_pos hl hg)
    (gap_penalty hG hl.le hint) hD (fun x hx ↦ apply_mem_gaugeInvariant hDG hx) hD0 hVs hv0 hv hv4
    (resolvent_spec hG (mul_ne_zero hl.ne' hc0) hV hc) le_rfl (by positivity)
    (fun x _ ↦ re_inner_resolvent_le hd hd0 hv x) (isSymmetric_effectiveWith hD hDG hVs l c)
    (coe_effectiveWith_apply D hDG _ l c) he hel
  simpa only [add_zero] using h

end Spectrum

end GaussPenaltyBound

end LGT
