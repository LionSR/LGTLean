/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-!
# Effective gauge invariance from a Gauss-law penalty

In the simulation proposals in which gauge invariance is not fundamental, the Hamiltonian
contains a large penalty `H_G = λ Σ_n G_n²` for violations of the Gauss law, and terms `V` that
violate it. An effective Hamiltonian for the gauge-invariant sector (`G_n = 0` for every `n`)
is then obtained in perturbation theory: at first order `P V P`, at second order
`-P V (H_G - E₀)⁻¹ V P` with `E₀ = 0` the energy of the sector.

The algebra behind the second order is exact. Let every term `V_k` of `V` shift the Gauss
generators by numbers, `G_n V_k = V_k (G_n + δ_{k,n})`, with the same `Σ_n δ_{k,n}² = c` for
all `k`; in the proposals each term is a hop of an atom between two links and shifts the Gauss
law by `±1` at two vertices, so `c = 2`. Then:

* `V` maps a gauge-invariant vector into the eigenspace of `H_G` with eigenvalue `λ c`, so
  `P V P = 0` and the resolvent acts on `V P` as the scalar `(λ c)⁻¹`; the second-order term
  is exactly `-(λ c)⁻¹ P V² P`;
* a product `V_k V_l` keeps a vector gauge invariant when `δ_k + δ_l = 0`, and otherwise its
  gauge-invariant component vanishes: the second-order term keeps only pairs of hops that
  restore the Gauss law, the plaquettes and the hops followed by their inverses.

That this term governs the low-energy spectrum, up to `O(‖V‖³ / λ²)`, is proved on a
finite-dimensional space in `LGT.GaussPenaltyBound`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760) and the figure
`fig:Generation-of-plaquette` (lines 1815–1834); the review gives no formula for the second-order
term.

## Main definitions

* `LGT.GaussPenalty.penalty` — `H_G = λ Σ_n G_n²`.
* `LGT.GaussPenalty.Shifts` — `G_n V = V (G_n + δ_n)`.

## Main results

* `LGT.GaussPenalty.penalty_apply_sum` — `H_G V v = λ c V v` for gauge-invariant `v`.
* `LGT.GaussPenalty.proj_apply_eq_zero` — `P V P = 0`.
* `LGT.GaussPenalty.secondOrder_eq` — the second-order term is `-(λ c)⁻¹ P V² P`.
* `LGT.GaussPenalty.isGaugeInvariant_mul`, `LGT.GaussPenalty.proj_mul_apply_eq_zero` — only the
  pairs restoring the Gauss law survive.
-/

namespace LGT

namespace GaussPenalty

variable {𝕜 : Type*} [Field 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M] {ι : Type*}
  [Fintype ι] (G : ι → Module.End 𝕜 M)

/-- The penalty `H_G = λ Σ_n G_n²`. Source: arXiv:1503.02312, `eq:HG`. -/
def penalty (lam : 𝕜) : Module.End 𝕜 M :=
  lam • ∑ n, G n * G n

/-- A vector satisfies the Gauss law: `G_n v = 0` for every `n`. -/
def IsGaugeInvariant (v : M) : Prop :=
  ∀ n, G n v = 0

/-- The operator `V` shifts the Gauss generators by `δ`: `G_n V = V (G_n + δ_n)`. -/
def Shifts (V : Module.End 𝕜 M) (δ : ι → 𝕜) : Prop :=
  ∀ n, G n * V = V * (G n + δ n • 1)

variable {G}

omit [Fintype ι] in
theorem gauss_apply_of_shifts {V : Module.End 𝕜 M} {δ : ι → 𝕜} (hV : Shifts G V δ) {v : M}
    (hv : IsGaugeInvariant G v) (n : ι) : G n (V v) = δ n • V v := by
  have h := LinearMap.congr_fun (hV n) v
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, hv n, zero_add, map_smul] at h
  exact h

theorem penalty_apply_of_isGaugeInvariant (lam : 𝕜) {v : M} (hv : IsGaugeInvariant G v) :
    penalty G lam v = 0 := by
  simp [penalty, LinearMap.sum_apply, hv _]

/-- **One term of `V` raises the penalty energy to `λ Σ_n δ_n²`.** -/
theorem penalty_apply_of_shifts (lam : 𝕜) {V : Module.End 𝕜 M} {δ : ι → 𝕜} (hV : Shifts G V δ)
    {v : M} (hv : IsGaugeInvariant G v) :
    penalty G lam (V v) = (lam * ∑ n, δ n ^ 2) • V v := by
  simp only [penalty, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    gauss_apply_of_shifts hV hv, map_smul, smul_smul, ← Finset.sum_smul, Finset.mul_sum, sq]

/-- **`V` maps the gauge-invariant sector into the eigenspace `λ c` of the penalty**, when every
term `V_k` shifts the Gauss generators by `δ_k` with `Σ_n δ_{k,n}² = c`. -/
theorem penalty_apply_sum {κ : Type*} [Fintype κ] (lam c : 𝕜) {V : κ → Module.End 𝕜 M}
    {δ : κ → ι → 𝕜} (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = c) {v : M}
    (hv : IsGaugeInvariant G v) :
    penalty G lam ((∑ k, V k) v) = (lam * c) • (∑ k, V k) v := by
  simp only [LinearMap.sum_apply, map_sum, penalty_apply_of_shifts lam (hV _) hv, hc,
    Finset.smul_sum]

/-- A gauge-invariant vector in the eigenspace `μ ≠ 0` of the penalty vanishes. -/
theorem eq_zero_of_penalty_eq_smul {lam μ : 𝕜} (hμ : μ ≠ 0) {w : M}
    (hw : IsGaugeInvariant G w) (h : penalty G lam w = μ • w) : w = 0 := by
  rw [penalty_apply_of_isGaugeInvariant lam hw] at h
  rw [← inv_smul_smul₀ hμ w, ← h, smul_zero]

/-- **`P V P = 0`**: for an operator `P` onto gauge-invariant vectors that commutes with the
penalty (such as the spectral projection onto its kernel), `P V v = 0` for gauge-invariant `v`,
provided `λ c ≠ 0`. -/
theorem proj_apply_eq_zero {κ : Type*} [Fintype κ] {lam c : 𝕜} (hlc : lam * c ≠ 0)
    {V : κ → Module.End 𝕜 M} {δ : κ → ι → 𝕜} (hV : ∀ k, Shifts G (V k) (δ k))
    (hc : ∀ k, ∑ n, δ k n ^ 2 = c) (P : Module.End 𝕜 M) (hP : ∀ w, IsGaugeInvariant G (P w))
    (hPH : Commute P (penalty G lam)) {v : M} (hv : IsGaugeInvariant G v) :
    P ((∑ k, V k) v) = 0 := by
  refine eq_zero_of_penalty_eq_smul (lam := lam) hlc (hP _) ?_
  rw [← mul_apply_eq_comp, ← hPH.eq, mul_apply_eq_comp, penalty_apply_sum lam c hV hc hv,
    map_smul]

/-- **The second-order term is `-(λ c)⁻¹ P V² P`**: for any operator `R` that inverts the
penalty on its eigenspace `λ c` (the resolvent `(H_G - E₀)⁻¹` there, with `E₀ = 0`),
`-P V R V v = -(λ c)⁻¹ P V² v` for gauge-invariant `v`. -/
theorem secondOrder_eq {κ : Type*} [Fintype κ] (lam c : 𝕜) {V : κ → Module.End 𝕜 M}
    {δ : κ → ι → 𝕜} (hV : ∀ k, Shifts G (V k) (δ k)) (hc : ∀ k, ∑ n, δ k n ^ 2 = c)
    (P R : Module.End 𝕜 M) (hR : ∀ w, penalty G lam w = (lam * c) • w → R w = (lam * c)⁻¹ • w)
    {v : M} (hv : IsGaugeInvariant G v) :
    -(P * (∑ k, V k) * R * (∑ k, V k)) v = -(lam * c)⁻¹ • (P * (∑ k, V k) * (∑ k, V k)) v := by
  simp only [mul_apply_eq_comp, hR _ (penalty_apply_sum lam c hV hc hv), map_smul, neg_smul]

omit [Fintype ι] in
/-- A scalar multiple of an operator shifting the Gauss generators by `δ` shifts them by `δ`. -/
theorem Shifts.smul {V : Module.End 𝕜 M} {δ : ι → 𝕜} (hV : Shifts G V δ) (a : 𝕜) :
    Shifts G (a • V) δ := fun n ↦ by
  rw [mul_smul_comm, hV n, smul_mul_assoc]

omit [Fintype ι] in
/-- Products of terms shift by the sum of the shifts. -/
theorem Shifts.mul {V W : Module.End 𝕜 M} {δ δ' : ι → 𝕜} (hV : Shifts G V δ)
    (hW : Shifts G W δ') : Shifts G (V * W) (δ + δ') := by
  intro n
  rw [← mul_assoc, hV n, mul_assoc, add_mul, hW n]
  simp only [Pi.add_apply, add_smul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    ← mul_assoc]
  rw [add_assoc, add_comm (δ' n • (V * W))]

omit [Fintype ι] in
/-- **A pair of terms restoring the Gauss law keeps a vector gauge invariant**: if `V` shifts by
`δ` and `W` by `-δ`, then `V W v` is gauge invariant for gauge-invariant `v`. -/
theorem isGaugeInvariant_mul {V W : Module.End 𝕜 M} {δ : ι → 𝕜} (hV : Shifts G V δ)
    (hW : Shifts G W (-δ)) {v : M} (hv : IsGaugeInvariant G v) :
    IsGaugeInvariant G ((V * W) v) := fun n ↦ by
  rw [gauss_apply_of_shifts (hV.mul hW) hv n, add_neg_cancel, Pi.zero_apply, zero_smul]

omit [Fintype ι] in
/-- **Pairs not restoring the Gauss law drop out**: if `V W` shifts by `δ ≠ 0`, the
gauge-invariant component `P V W v` of a gauge-invariant `v` vanishes, for any `P` onto
gauge-invariant vectors that commutes with the Gauss generators. -/
theorem proj_mul_apply_eq_zero {V W : Module.End 𝕜 M} {δ δ' : ι → 𝕜} (hV : Shifts G V δ)
    (hW : Shifts G W δ') (hδ : δ + δ' ≠ 0) (P : Module.End 𝕜 M)
    (hP : ∀ w, IsGaugeInvariant G (P w)) (hPG : ∀ n, Commute P (G n)) {v : M}
    (hv : IsGaugeInvariant G v) : P ((V * W) v) = 0 := by
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hδ
  have h := hP ((V * W) v) n
  rw [← mul_apply_eq_comp, ← (hPG n).eq, mul_apply_eq_comp,
    gauss_apply_of_shifts (hV.mul hW) hv n, map_smul] at h
  rw [← inv_smul_smul₀ hn (P ((V * W) v)), h, smul_zero]

end GaussPenalty

end LGT
