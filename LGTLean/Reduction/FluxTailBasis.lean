/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisL2
import LGTLean.Net.Charge
import LGTLean.Reduction.FluxTailShift

/-!
# Exponential tails for a Hamiltonian given on states of finite support

Let `b` be the basis of a space of states of finite support, such as the representation basis of a
lattice gauge theory with untruncated links, and let

`H = d + Σ_k (A_k + A_k†)`

with `d` diagonal in `b` and unbounded, and `A_k` bounded. Let `N` be diagonal with integer
eigenvalues `m`, and let every `A_k` carry a charge `l_k ∈ {0, 1, -1}` of `N`. If a state supported
on `m > Λ₀`, or on `m < -Λ₀`, has energy at least `E₀ + (a/2) Λ₀²`, then every state `ψ` of a
low-energy window of `H` of width at most `a Λ₀² / 4` above `E₀` satisfies

`Σ_{|m| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(√(a/v) Λ₀ / 8)) ‖ψ‖²`,

where `v` bounds the sum of the norms of the `A_k` of charge `±1`
(`LGT.FluxTail.tsum_abs_tail_le_of_hasCharge`). The states of the window are square-summable, not of
finite support: the window consists of solutions of the eigenvalue equations of `H`, or of
combinations of them, with no truncation.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.boundedPart` — the operator `Σ_k (A_k + A_k†)` on `ℓ²(X)`.

## Main results

* `LGT.FluxTail.actL2_eq` — the action of `H` on `ℓ²(X)`.
* `LGT.FluxTail.isShift_extend` — an operator of charge `l` shifts the coordinate by `l`.
* `LGT.FluxTail.tsum_abs_tail_le_of_hasCharge` — **the exponential tail bound**.
-/

open scoped ENNReal ComplexConjugate lp
open ManyBody

noncomputable section

namespace LGT

namespace FluxTail

variable {X K M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

/-- **An operator of charge `l` shifts the coordinate by `l`.** -/
theorem isShift_extend {N A : Module.End ℂ M} {m : X → ℤ} (hN : ∀ x, N (b x) = (m x : ℂ) • b x)
    {l : ℤ} (hA : HasCharge N (l : ℂ) A) {β : ℝ} (hβ : IsL2Bounded b A β) :
    IsShift m l (extendL2 b A) := by
  classical
  intro g C hg ψ
  have h : ∀ x, extendL2 b A (mulOp (fun x ↦ g (m x)) C (fun _ ↦ hg _) (toL2 b (b x))) =
      mulOp (fun x ↦ g (m x - l)) C (fun _ ↦ hg _) (extendL2 b A (toL2 b (b x))) := fun x ↦ by
    have h1 : mulOp (fun x ↦ g (m x)) C (fun _ ↦ hg _) (toL2 b (b x)) =
        (g (m x) : ℂ) • toL2 b (b x) := by
      refine lp.ext <| funext fun x' ↦ ?_
      rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, toL2_apply, smul_eq_mul, b.repr_self,
        Finsupp.single_apply]
      split_ifs with hx
      · rw [hx]
      · simp
    rw [h1, map_smul, extendL2_toL2 hβ]
    refine lp.ext <| funext fun x' ↦ ?_
    rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, toL2_apply, smul_eq_mul]
    by_cases h0 : b.repr (A (b x)) x' = 0
    · rw [h0, mul_zero, mul_zero]
    · have h2 := congrArg (fun v ↦ b.repr v x') (hA.smul_apply (hN x))
      simp only [repr_of_diagonal hN, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
      have h3 : m x' = m x + l := by exact_mod_cast mul_right_cancel₀ h0 h2
      rw [h3, add_sub_cancel_right]
  refine (denseRange_toL2 b).induction_on
    (p := fun ψ ↦ extendL2 b A (mulOp (fun x ↦ g (m x)) C (fun _ ↦ hg _) ψ) =
      mulOp (fun x ↦ g (m x - l)) C (fun _ ↦ hg _) (extendL2 b A ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
  have := b.ext (f₁ := ((extendL2 b A).toLinearMap ∘ₗ
      (mulOp (fun x ↦ g (m x)) C fun _ ↦ hg _).toLinearMap) ∘ₗ toL2 b)
    (f₂ := ((mulOp (fun x ↦ g (m x - l)) C fun _ ↦ hg _).toLinearMap ∘ₗ
      (extendL2 b A).toLinearMap) ∘ₗ toL2 b) h
  exact LinearMap.congr_fun this y

/-- **The action of a diagonal operator plus a bounded symmetric operator** on square-summable
functions. -/
theorem actL2_eq_of_isAdjoint {H T : Module.End ℂ M} {d : X → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hT : IsL2Bounded b T v) (hadj : IsAdjoint b T T)
    (hH : ∀ x, H (b x) = (d x : ℂ) • b x + T (b x)) (ψ : ℓ²(X, ℂ)) (x : X) :
    actL2 b H ψ x = d x * ψ x + extendL2 b T ψ x := by
  rw [actL2, hH, map_add, map_smul, inner_add_left, inner_smul_left, inner_toL2_basis,
    Complex.conj_ofReal, ← extendL2_toL2 hT, ← adjoint_extendL2 hv hT hadj,
    ContinuousLinearMap.adjoint_inner_left, inner_toL2_basis, adjoint_extendL2 hv hT hadj]

theorem isSelfAdjoint_extend {T : Module.End ℂ M} {v : ℝ} (hv : 0 ≤ v) (hT : IsL2Bounded b T v)
    (hadj : IsAdjoint b T T) : IsSelfAdjoint (extendL2 b T) :=
  adjoint_extendL2 hv hT hadj

variable [Fintype K]

variable (b) in
/-- **The bounded part** `Σ_k (A_k + A_k†)` of the Hamiltonian, on `ℓ²(X)`. -/
def boundedPart (A : K → Module.End ℂ M) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ∑ k, (extendL2 b (A k) + ContinuousLinearMap.adjoint (extendL2 b (A k)))

theorem isSelfAdjoint_boundedPart (A : K → Module.End ℂ M) : IsSelfAdjoint (boundedPart b A) :=
  isSelfAdjoint_sum_add_adjoint _

theorem norm_boundedPart_le {A : K → Module.End ℂ M} {β : K → ℝ} (h0 : ∀ k, 0 ≤ β k)
    (hβ : ∀ k, IsL2Bounded b (A k) (β k)) : ‖boundedPart b A‖ ≤ 2 * ∑ k, β k := by
  rw [boundedPart, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_add_le _ _).trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  linarith [norm_extendL2_le (h0 k) (hβ k)]

variable {H : Module.End ℂ M} {d : X → ℝ} {A A' : K → Module.End ℂ M} {β : K → ℝ}

/-- The bounded part on states of finite support. -/
theorem boundedPart_toL2 (h0 : ∀ k, 0 ≤ β k) (hβ : ∀ k, IsL2Bounded b (A k) (β k))
    (hadj : ∀ k, IsAdjoint b (A k) (A' k)) (y : M) :
    boundedPart b A (toL2 b y) = toL2 b (∑ k, (A k y + A' k y)) := by
  rw [boundedPart, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_apply, adjoint_extendL2 (h0 k) (hβ k) (hadj k), extendL2_toL2 (hβ k),
    extendL2_toL2 ((hβ k).adjoint (h0 k) (hadj k)), map_add]

/-- **The action of the Hamiltonian on square-summable functions** is the diagonal term plus the
bounded part. -/
theorem actL2_eq (h0 : ∀ k, 0 ≤ β k) (hβ : ∀ k, IsL2Bounded b (A k) (β k))
    (hadj : ∀ k, IsAdjoint b (A k) (A' k))
    (hH : ∀ x, H (b x) = (d x : ℂ) • b x + ∑ k, (A k (b x) + A' k (b x))) (ψ : ℓ²(X, ℂ)) (x : X) :
    actL2 b H ψ x = d x * ψ x + boundedPart b A ψ x := by
  rw [actL2, hH, map_add, map_smul, ← boundedPart_toL2 h0 hβ hadj, inner_add_left, inner_smul_left,
    inner_toL2_basis, Complex.conj_ofReal]
  congr 1
  have h := (isSelfAdjoint_boundedPart (b := b) A)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at h
  exact (h (toL2 b (b x)) ψ).trans (inner_toL2_basis b x _)

/-- The energy of a state of finite support. -/
theorem re_basisInner_eq (h0 : ∀ k, 0 ≤ β k) (hβ : ∀ k, IsL2Bounded b (A k) (β k))
    (hadj : ∀ k, IsAdjoint b (A k) (A' k))
    (hH : ∀ x, H (b x) = (d x : ℂ) • b x + ∑ k, (A k (b x) + A' k (b x)))
    {S : Finset X} {y : M} (hy : ∀ x ∉ S, b.repr y x = 0) :
    (basisInner b y (H y)).re = ∑ x ∈ S, d x * ‖toL2 b y x‖ ^ 2 +
      (inner ℂ (toL2 b y) (boundedPart b A (toL2 b y))).re := by
  have hHy : H y = ∑ x ∈ S, (d x * b.repr y x) • b x + ∑ k, (A k y + A' k y) := by
    have hd : H y = b.constr ℂ (fun x ↦ (d x : ℂ) • b x) y + ∑ k, (A k y + A' k y) := by
      have := b.ext (f₁ := H) (f₂ := b.constr ℂ (fun x ↦ (d x : ℂ) • b x) + ∑ k, (A k + A' k))
        fun x ↦ by
          rw [hH, LinearMap.add_apply, b.constr_basis, LinearMap.sum_apply]
          rfl
      rw [this, LinearMap.add_apply, LinearMap.sum_apply]
      rfl
    rw [hd, b.constr_apply, Finsupp.sum_of_support_subset (s := S)]
    · congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul, mul_comm]
    · intro x hx
      by_contra h
      exact (Finsupp.mem_support_iff.1 hx) (hy x h)
    · simp
  rw [hHy, map_add, Complex.add_re, ← inner_toL2 b y (∑ k, (A k y + A' k y)),
    boundedPart_toL2 h0 hβ hadj, map_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, ← star_basisInner, basisInner_basis_left, toL2_apply, smul_eq_mul,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- **Exponential tails for a Hamiltonian given on states of finite support.** Let
`H = d + Σ_k (A_k + A_k†)`, with `d` diagonal in the basis `b`, let `N` be diagonal with integer
eigenvalues `m`, and let `A_k`, of norm at most `β_k`, carry the charge `l_k ∈ {0, 1, -1}` of `N`;
let `v` bound the sum of the `β_k` with `l_k ≠ 0`. If a state of finite support on `Λ₀ < σ m`,
`σ = ±1`, has energy at least `E₀ + (a/2) Λ₀²`, then for every low-energy window of width
`ω ≤ a Λ₀² / 4` above `E₀` and every `ψ` in it,
`Σ_{|m| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(√(a/v) Λ₀ / 8)) ‖ψ‖²`. -/
theorem tsum_abs_tail_le_of_hasCharge (h0 : ∀ k, 0 ≤ β k) (hβ : ∀ k, IsL2Bounded b (A k) (β k))
    (hadj : ∀ k, IsAdjoint b (A k) (A' k))
    (hH : ∀ x, H (b x) = (d x : ℂ) • b x + ∑ k, (A k (b x) + A' k (b x)))
    {N : Module.End ℂ M} {m : X → ℤ} (hN : ∀ x, N (b x) = (m x : ℂ) • b x) {l : K → ℤ}
    (hl : ∀ k, |l k| ≤ 1) (hA : ∀ k, HasCharge N (l k : ℂ) (A k)) {a v : ℝ} (ha : 0 < a)
    (hv : 0 < v) (hlv : ∑ k, (if l k = 0 then 0 else β k) ≤ v) {E₀ ω : ℝ} {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀)
    (hgap : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ y : M, (∀ x, b.repr y x ≠ 0 → (Λ₀ : ℤ) < σ * m x) →
      (E₀ + a * Λ₀ ^ 2 / 2) * (basisInner b y y).re ≤ (basisInner b y (H y)).re)
    {W : Submodule ℂ ℓ²(X, ℂ)} (hW : IsWindow (actL2 b H) W E₀ ω) (hω : ω ≤ a * Λ₀ ^ 2 / 4)
    {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ W) :
    ∑' x, {x | 2 * (Λ₀ : ℤ) ≤ |m x|}.indicator (fun x ↦ ‖ψ x‖ ^ 2) x ≤
      8 * Real.exp (-(4 * Λ₀ * Real.arsinh (√(a / v) * Λ₀ / 8))) * ‖ψ‖ ^ 2 := by
  classical
  refine tsum_abs_tail_le_of_sides fun σ hσ ↦ ?_
  have hΛr : (0 : ℝ) < Λ₀ := by exact_mod_cast hΛ₀
  have hNσ : ∀ x, ((σ : ℂ) • N) (b x) = ((σ * m x : ℤ) : ℂ) • b x := fun x ↦ by
    rw [LinearMap.smul_apply, hN, smul_smul]
    push_cast
    rfl
  have hAσ : ∀ k, HasCharge ((σ : ℂ) • N) ((σ * l k : ℤ) : ℂ) (A k) := fun k ↦ by
    have := hA k
    rw [HasCharge.iff_mul_eq] at this ⊢
    rw [smul_mul_assoc, this, mul_smul_comm, smul_add, smul_smul]
    push_cast
    rfl
  have hcosh := Real.one_le_cosh (tailRate a v Λ₀)
  refine tsum_tail_le_of_shift (δ := a * Λ₀ ^ 2 / 2) (d := d)
    (fun k ↦ norm_extendL2_le (h0 k) (hβ k))
    (m := fun x ↦ σ * m x) (l := fun k ↦ σ * l k)
    (fun k ↦ isShift_extend hNσ (hAσ k) (hβ k)) (E₀ := E₀) (ω := ω) ?_ ?_
    (tailRate_nonneg a v Λ₀) ?_ ?_ Λ₀ hψ
  · exact (funext fun ψ ↦ funext fun x ↦ actL2_eq h0 hβ hadj hH ψ x :
      actL2 b H = _) ▸ hW
  · nlinarith [mul_pos ha (pow_pos hΛr 2)]
  · intro S y hyS hym
    -- `y` is a state of finite support
    set y' : M := ∑ x ∈ S, y x • b x with hy'
    have hyy : toL2 b y' = y := by
      refine lp.ext <| funext fun x ↦ ?_
      rw [toL2_apply, hy', map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hx
      · rfl
      · exact (hyS x hx).symm
    have hrepr : ∀ x, b.repr y' x = y x := fun x ↦ by rw [← toL2_apply, hyy]
    have h := hgap σ hσ y' fun x hx ↦ hym x (by rwa [← hrepr])
    rw [re_basisInner_eq h0 hβ hadj hH (S := S) fun x hx ↦ by rw [hrepr, hyS x hx],
      ← norm_sq_toL2, hyy] at h
    exact h
  · -- only the charged terms contribute
    have hterm : ∀ k, β k * (2 * Real.cosh (tailRate a v Λ₀ * ((σ * l k : ℤ) : ℝ)) - 2) =
        (if l k = 0 then 0 else β k) * (2 * Real.cosh (tailRate a v Λ₀) - 2) := fun k ↦ by
      have hc : l k = 0 ∨ σ * l k = 1 ∨ σ * l k = -1 := by
        have := abs_le.1 (hl k)
        rcases hσ with rfl | rfl <;> omega
      rcases hc with hc | hc | hc
      · simp [hc]
      · have : l k ≠ 0 := by rintro h; simp [h] at hc
        rw [hc, ite_eq_right this]
        simp
      · have : l k ≠ 0 := by rintro h; simp [h] at hc
        rw [hc, ite_eq_right this]
        simp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_right hlv
      (by linarith : 0 ≤ 2 * Real.cosh (tailRate a v Λ₀) - 2)
    linarith [mul_cosh_tailRate ha hv Λ₀]

end FluxTail

end LGT
