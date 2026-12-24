/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The perturbative series of an effective Hamiltonian

Let `H₀` have the projection `P` onto its kernel and the reduced resolvent `K`: `K` inverts `H₀`
off the kernel and vanishes on it (`LGT.IsReducedResolvent`). For a perturbation `A` of any size
the time-independent perturbation series of the effective Hamiltonian on the kernel has the first
four orders

* `H⁽¹⁾ = P A P`, `H⁽²⁾ = -P A K A P`,
* `H⁽³⁾ = P A K A K A P - ½ {P A K² A P, P A P}`,
* `H⁽⁴⁾ = -P A K A K A K A P + ½ {P A K² A P, P A K A P}
    + ½ {P A K² A K A P + P A K A K² A P, P A P} - ½ {P A K³ A P, (P A P)²}`

(Soliverez, J. Phys. C 2 (1969) 2161, the series used by Zohar, Cirac and Reznik,
arXiv:1303.5040v3, lines 1069–1115, which prints the first three orders). These are identities in
an algebra: no norm, no inner product and no bound on `A` enter, so they hold for operators on
finitely supported wave functions, with `A` unbounded in any norm.

The orders are determined by the wave operator `W = P + W₁ + W₂ + W₃ + ⋯`: it intertwines,
`(H₀ + A) W = W (H⁽¹⁾ + H⁽²⁾ + ⋯)` order by order in `A` (`mul_waveOp_one` to
`proj_mul_waveOp_four`), it is an isometry, `W† W = P`, order by order
(`star_waveOp_normalization`), and its component `P W` is self-adjoint
(`isSelfAdjoint_proj_mul_waveOp`), which fixes the freedom of a unitary on the kernel.

The statements mention no gauge theory; they belong in QICLean, beside the bounds of
`LGTLean/Reduction/Feshbach.lean`, and move there with them.

## Main definitions

* `LGT.IsReducedResolvent` — `K` is the reduced resolvent of `H₀` and `P` the projection onto its
  kernel.
* `LGT.EffectiveSeries.first`, `second`, `third`, `fourth` — the orders of the effective
  Hamiltonian.

## Main results

* `LGT.IsReducedResolvent.proj_apply_of_eigen`, `LGT.IsReducedResolvent.apply_of_eigen` — `P` and
  `K` on the eigenvectors of `H₀`.
* `LGT.exists_isReducedResolvent` — an operator diagonal in some basis has a reduced resolvent.
* `LGT.EffectiveSeries.proj_mul_waveOp_four` — the intertwining relation through order four.
-/

noncomputable section

namespace LGT

/-- **The reduced resolvent**: `P` is the projection onto the kernel of `H₀` along its range, and
`K` inverts `H₀` on the range and vanishes on the kernel. Source: arXiv:1303.5040v3, lines
1069–1074 (`𝒦 = Σ_{α ∉ M₀} |α⟩⟨α| / (E_C(α) - E_C(0))`, with `E_C(0) = 0`). -/
structure IsReducedResolvent {𝒜 : Type*} [Ring 𝒜] (H₀ P K : 𝒜) : Prop where
  proj_mul_proj : P * P = P
  mul_proj : H₀ * P = 0
  proj_mul : P * H₀ = 0
  proj_mul_resolvent : P * K = 0
  resolvent_mul_proj : K * P = 0
  mul_resolvent : H₀ * K = 1 - P
  resolvent_mul : K * H₀ = 1 - P

namespace IsReducedResolvent

variable {𝕜 M : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M] {H₀ P K : Module.End 𝕜 M}

/-- `P` fixes the kernel of `H₀`. -/
theorem proj_apply_of_ker (h : IsReducedResolvent H₀ P K) {x : M} (hx : H₀ x = 0) : P x = x := by
  have h' := LinearMap.congr_fun h.resolvent_mul x
  rw [Module.End.mul_apply, hx, map_zero, LinearMap.sub_apply, Module.End.one_apply] at h'
  exact (sub_eq_zero.mp h'.symm).symm

/-- `K` vanishes on the kernel of `H₀`. -/
theorem apply_of_ker (h : IsReducedResolvent H₀ P K) {x : M} (hx : H₀ x = 0) : K x = 0 := by
  rw [← h.proj_apply_of_ker hx, ← Module.End.mul_apply, h.resolvent_mul_proj,
    LinearMap.zero_apply]

/-- `P` vanishes on the eigenvectors of nonzero eigenvalue. -/
theorem proj_apply_of_eigen (h : IsReducedResolvent H₀ P K) {x : M} {w : 𝕜} (hw : w ≠ 0)
    (hx : H₀ x = w • x) : P x = 0 := by
  have h' := LinearMap.congr_fun h.proj_mul x
  rw [Module.End.mul_apply, hx, map_smul, LinearMap.zero_apply] at h'
  exact (smul_eq_zero.mp h').resolve_left hw

/-- `K` divides an eigenvector by its nonzero eigenvalue. -/
theorem apply_of_eigen (h : IsReducedResolvent H₀ P K) {x : M} {w : 𝕜} (hw : w ≠ 0)
    (hx : H₀ x = w • x) : K x = w⁻¹ • x := by
  have h' := LinearMap.congr_fun h.resolvent_mul x
  rw [Module.End.mul_apply, hx, map_smul, LinearMap.sub_apply, Module.End.one_apply,
    h.proj_apply_of_eigen hw hx, sub_zero] at h'
  rw [eq_inv_smul_iff₀ hw, h']

end IsReducedResolvent

/-- **An operator diagonal in some basis has a reduced resolvent.** -/
theorem exists_isReducedResolvent {𝕜 M ι : Type*} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    (b : Module.Basis ι 𝕜 M) {H₀ : Module.End 𝕜 M} {w : ι → 𝕜} (h : ∀ i, H₀ (b i) = w i • b i) :
    ∃ P K, IsReducedResolvent H₀ P K := by
  classical
  refine ⟨b.constr 𝕜 fun i ↦ if w i = 0 then b i else 0, b.constr 𝕜 fun i ↦ (w i)⁻¹ • b i, ?_⟩
  constructor <;> refine b.ext fun i ↦ ?_ <;> by_cases hi : w i = 0 <;>
    simp [Module.Basis.constr_basis, h, hi, smul_smul]

namespace EffectiveSeries

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- The first order `P A P`. Source: arXiv:1303.5040v3, line 1080. -/
def first (P A : 𝒜) : 𝒜 :=
  P * A * P

/-- The second order `-P A K A P`. Source: arXiv:1303.5040v3, line 1080. -/
def second (P K A : 𝒜) : 𝒜 :=
  -(P * A * K * A * P)

/-- The third order `P A K A K A P - ½ {P A K² A P, P A P}`. Source: arXiv:1303.5040v3,
line 1096. -/
def third (P K A : 𝒜) : 𝒜 :=
  P * A * K * A * K * A * P -
    (2⁻¹ : ℂ) • (P * A * K * K * A * P * first P A + first P A * (P * A * K * K * A * P))

/-- The fourth order of the effective Hamiltonian. For `P A P = 0` only the first two terms
remain, the case used in arXiv:1303.5040v3, lines 1121–1123, for the hopping. -/
def fourth (P K A : 𝒜) : 𝒜 :=
  -(P * A * K * A * K * A * K * A * P) +
    (2⁻¹ : ℂ) • (P * A * K * K * A * P * (P * A * K * A * P) +
      P * A * K * A * P * (P * A * K * K * A * P)) +
    (2⁻¹ : ℂ) • ((P * A * K * K * A * K * A * P + P * A * K * A * K * K * A * P) * first P A +
      first P A * (P * A * K * K * A * K * A * P + P * A * K * A * K * K * A * P)) -
    (2⁻¹ : ℂ) • (P * A * K * K * K * A * P * (first P A * first P A) +
      first P A * first P A * (P * A * K * K * K * A * P))

/-! ### The wave operator -/

/-- The first order of the wave operator. -/
def waveOp₁ (P K A : 𝒜) : 𝒜 :=
  -(K * A * P)

/-- The second order of the wave operator. -/
def waveOp₂ (P K A : 𝒜) : 𝒜 :=
  K * A * K * A * P - K * K * A * P * first P A - (2⁻¹ : ℂ) • (P * A * K * K * A * P)

/-- The third order of the wave operator. -/
def waveOp₃ (P K A : 𝒜) : 𝒜 :=
  -(K * A * waveOp₂ P K A) + K * waveOp₂ P K A * first P A + K * waveOp₁ P K A * second P K A +
    (2⁻¹ : ℂ) • (P * A * K * K * A * K * A * P + P * A * K * A * K * K * A * P -
      P * A * K * K * K * A * P * first P A - first P A * (P * A * K * K * K * A * P))

variable {H₀ P K : 𝒜}

omit [Algebra ℂ 𝒜] in
/-- The relations of the reduced resolvent, in the form used to rewrite right-associated words. -/
private theorem relations (h : IsReducedResolvent H₀ P K) :
    (∀ x, P * (P * x) = P * x) ∧ (∀ x, H₀ * (P * x) = 0) ∧ (∀ x, P * (K * x) = 0) ∧
      (∀ x, K * (P * x) = 0) ∧ ∀ x, H₀ * (K * x) = x - P * x := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> rw [← mul_assoc]
  · rw [h.proj_mul_proj]
  · rw [h.mul_proj, zero_mul]
  · rw [h.proj_mul_resolvent, zero_mul]
  · rw [h.resolvent_mul_proj, zero_mul]
  · rw [h.mul_resolvent, sub_mul, one_mul]

omit [Algebra ℂ 𝒜] in
/-- **The intertwining relation at first order.** -/
theorem mul_waveOp_one (h : IsReducedResolvent H₀ P K) (A : 𝒜) :
    H₀ * waveOp₁ P K A + A * P = P * first P A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations h
  simp only [waveOp₁, first, mul_assoc, mul_neg, h1, h5]
  abel

/-- **The intertwining relation at second order.** -/
theorem mul_waveOp_two (h : IsReducedResolvent H₀ P K) (A : 𝒜) :
    H₀ * waveOp₂ P K A + A * waveOp₁ P K A =
      P * second P K A + waveOp₁ P K A * first P A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations h
  simp only [waveOp₁, waveOp₂, first, second, mul_assoc, mul_neg, neg_mul, mul_sub, mul_smul_comm,
    h1, h2, h3, h5]
  module

/-- **The intertwining relation at third order.** -/
theorem mul_waveOp_three (h : IsReducedResolvent H₀ P K) (A : 𝒜) :
    H₀ * waveOp₃ P K A + A * waveOp₂ P K A =
      P * third P K A + waveOp₁ P K A * second P K A + waveOp₂ P K A * first P A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations h
  simp only [waveOp₁, waveOp₂, waveOp₃, first, second, third, mul_assoc, mul_neg, neg_mul,
    mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul, smul_zero, h1,
    h2, h3, h4, h5]
  module

/-- **The intertwining relation at fourth order, on the kernel of `H₀`**: it determines the fourth
order of the effective Hamiltonian from the wave operator of the lower orders. -/
theorem proj_mul_waveOp_four (h : IsReducedResolvent H₀ P K) (A : 𝒜) :
    P * A * waveOp₃ P K A =
      fourth P K A + P * waveOp₂ P K A * second P K A + P * waveOp₃ P K A * first P A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations h
  simp only [waveOp₁, waveOp₂, waveOp₃, first, second, fourth, mul_assoc, mul_neg, neg_mul,
    mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
    smul_zero, h1, h3, h4]
  module

section Star

variable [StarRing 𝒜] [StarModule ℂ 𝒜] {A : 𝒜}

/-- **The components of the wave operator on the kernel are self-adjoint.** -/
theorem isSelfAdjoint_proj_mul_waveOp (h : IsReducedResolvent H₀ P K) (hP : star P = P)
    (hK : star K = K) (hA : star A = A) :
    IsSelfAdjoint (P * waveOp₁ P K A) ∧ IsSelfAdjoint (P * waveOp₂ P K A) ∧
      IsSelfAdjoint (P * waveOp₃ P K A) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations h
  simp only [IsSelfAdjoint, waveOp₁, waveOp₂, waveOp₃, first, second, mul_assoc, mul_neg,
    neg_mul, mul_sub, sub_mul, mul_add, mul_smul_comm, mul_zero, zero_mul, smul_zero, h1, h3, h4,
    star_neg, star_sub, star_add, star_smul, star_mul, star_zero, hP, hK, hA, star_inv₀,
    star_ofNat, neg_zero, true_and]
  module

/-- **The wave operator is an isometry order by order**: `W† W = P` through order three. -/
theorem star_waveOp_normalization (h : IsReducedResolvent H₀ P K) (hP : star P = P)
    (hK : star K = K) (hA : star A = A) :
    P * waveOp₁ P K A + star (waveOp₁ P K A) * P = 0 ∧
      P * waveOp₂ P K A + star (waveOp₁ P K A) * waveOp₁ P K A + star (waveOp₂ P K A) * P = 0 ∧
      P * waveOp₃ P K A + star (waveOp₁ P K A) * waveOp₂ P K A +
        star (waveOp₂ P K A) * waveOp₁ P K A + star (waveOp₃ P K A) * P = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations h
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [waveOp₁, waveOp₂, waveOp₃, first, second, mul_assoc, mul_neg,
      neg_mul, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero,
      zero_mul, smul_zero, h1,
      h3, h4, h.proj_mul_proj, h.resolvent_mul_proj, star_neg, star_sub, star_add, star_smul,
      star_mul, star_zero, hP, hK, hA, star_inv₀, star_ofNat] <;>
    module

end Star

end EffectiveSeries

end LGT
