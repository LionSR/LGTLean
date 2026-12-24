/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.ClusterGrowth
import LGTLean.Net.SchriefferWolff.RelativeDiagonal
import LGTLean.Net.SchriefferWolff.SeparatedLevels

/-!
# The splitting of all levels of a diagonal operator with quadratic growth

Let `T = γ f(l(k))` be a diagonal operator on `ℓ²(κ, ℂ)`, where the label `l(k)` of a configuration
`k` numbers the levels, of any degeneracy, and let the numbers `√(f(j) + 1)` for different labels
differ by at least `δ`. Let `A` be a symmetric operator with `‖A x‖ ≤ w ‖√(f(l) + 1) x‖`, and
`15 (π / (4 δ) + 1) w ≤ γ`. Then one unitary `e^S` with a bounded antihermitian `S` transforms
`T + A` to `T + K`, where `K` maps every level to itself
(`ManyBody.exists_isDomainConjugation_of_levels`). There may be infinitely many levels, and `A` may
be unbounded; no matrix element of `A` is assumed to vanish.

Two sequences of levels occur for a rotor and for the Casimir operator of `SU(2)`.

* `f(n) = n²`, as for the electric energy `g² E² / 2` of a `U(1)` link with `n = |E|`, or for a
  bosonic mode with the repulsion `U n²`: `δ = √2 - 1`
  (`ManyBody.sqrt_two_sub_one_le_abs_sqrt_sub`).
* `f(n) = n (n + 2)`, that is, `4 j (j + 1)` for the spin `j = n / 2`: `√(f(n) + 1) = n + 1` and
  `δ = 1` (`ManyBody.one_le_abs_sqrt_casimir_sub`).

In both cases `A` may have matrix elements that grow like `n`. For matrix elements that grow like
the energy, `n²`, the splitting of all levels fails in general, see
`LGTLean.Net.SchriefferWolff.ClusterGrowth`.

The file states no gauge theory and belongs in QICLean. The statements are not taken from a source.
-/

open Finset LGT Real
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ J M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **All levels of a diagonal operator at once.** Let `ω(k) = γ f(l(k))` with `f ≥ 0`, let the
numbers `√(f(j) + 1)` for different labels differ by at least `δ`, and let `A` be symmetric with
`‖A x‖ ≤ w ‖√(f(l) + 1) x‖` and `15 (π / (4 δ) + 1) w ≤ γ`. There are a bounded antihermitian `S`
without matrix elements inside a level and a symmetric `K` on the domain of `ω` that maps every
level to itself, with `e^S (ω + A) e^{-S} = ω + K` including the domains, and
`‖S‖ ≤ 2 (π / (4 δ) + 1) w / γ`. -/
theorem exists_isDomainConjugation_of_levels (l : κ → J) {f : J → ℝ} (hf : ∀ j, 0 ≤ f j)
    {γ δ w : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hsep : ∀ j k, j ≠ k → δ ≤ |√(f j + 1) - √(f k + 1)|) {A : Module.End ℂ M}
    (hA : IsSqrtL2Bounded b (fun k ↦ f (l k)) (-1) A w) (hw : 0 ≤ w)
    (hs : ∀ x y, basisInner b (A x) y = basisInner b x (A y))
    (hv : 15 * (π / (4 * δ) + 1) * w ≤ γ) :
    ∃ (S : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))
      (K : (diagonalOperator fun k ↦ γ * f (l k)).domain →ₗ[ℂ] ℓ²(κ, ℂ)),
      IsDomainConjugation (diagonalOperator fun k ↦ γ * f (l k))
        (relExtension b (fun k ↦ γ * f (l k)) A) S K ∧
      (∀ j, (cutoffSpace fun k ↦ l k = j).starProjection * S *
        (cutoffSpace fun k ↦ l k = j).starProjection = 0) ∧
      (∀ j (x : (diagonalOperator fun k ↦ γ * f (l k)).domain)
        (hx : (cutoffSpace fun k ↦ l k = j).starProjection x ∈
          (diagonalOperator fun k ↦ γ * f (l k)).domain),
        K ⟨_, hx⟩ = (cutoffSpace fun k ↦ l k = j).starProjection (K x)) ∧
      ‖S‖ ≤ 2 * (π / (4 * δ) + 1) * w / γ := by
  set ω : κ → ℝ := fun k ↦ γ * f (l k) with hω
  have hγ' : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hγs : √γ * √γ = γ := Real.mul_self_sqrt hγ.le
  have h1 : IsSqrtL2Bounded b ω (-γ) A (w / √γ) := fun x ↦ by
    refine (hA x).trans_eq ?_
    have h2 : diagonalEnd b (fun k ↦ (√(ω k - -γ) : ℂ)) x =
        (√γ : ℂ) • diagonalEnd b (fun k ↦ (√(f (l k) - -1) : ℂ)) x := by
      refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
      rw [map_smul, Finsupp.smul_apply, repr_diagonalEnd, repr_diagonalEnd, smul_eq_mul,
        ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hγ.le, hω]
      congr 4
      ring
    rw [h2, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ'.le, ← mul_assoc,
      div_mul_cancel₀ _ hγ'.ne']
  have hw' : 0 ≤ w / √γ := by positivity
  have h2 := h1.isRelL2Bounded hw'
  have h3 := isClusterSplitting_diagonalOperator ω l (ω := fun j ↦ γ * f j) (r := 0)
    (fun _ ↦ le_rfl) fun k ↦ by rw [sub_self, abs_zero, Pi.zero_apply]
  have h4 : ∀ j, (√γ * √(f j + 1)) ^ 2 = γ * f j + γ := fun j ↦ by
    rw [mul_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt (by linarith [hf j])]
    ring
  have h5 : π / (4 * (√γ * δ)) + 1 / √γ = (π / (4 * δ) + 1) / √γ := by
    field_simp
  have h6 : (π / (4 * δ) + 1) / √γ * (w / √γ) = (π / (4 * δ) + 1) * w / γ := by
    rw [div_mul_div_comm, hγs]
  obtain ⟨S, K, h7, h8, h9, h10, -, -⟩ := h3.exists_isDomainConjugation_of_sqrt
    (isSelfAdjoint_diagonalOperator ω) (c := -γ) (m := √γ) (Δ := √γ * δ)
    (d := fun j ↦ √γ * √(f j + 1)) hγ' (by positivity) (fun j ↦ by rw [h4]; ring)
    (fun j ↦ le_mul_of_one_le_right hγ'.le (Real.one_le_sqrt.mpr (by linarith [hf j])))
    (fun j k hjk ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos hγ']
      exact mul_le_mul_of_nonneg_left (hsep j k hjk) hγ'.le)
    (h2.relExtension_symm hw' hw' hs) hw'
    (h2.norm_relExtension_sq_le hw' hw' h1 fun k ↦ by
      have := mul_nonneg hγ.le (hf (l k))
      change -γ ≤ γ * f (l k)
      linarith) (by
      rw [h5, mul_assoc, h6, ← mul_div_assoc, div_le_one hγ, ← mul_assoc]
      exact hv)
  refine ⟨S, K, h7, h8, h9, h10.trans_eq ?_⟩
  rw [h5, mul_assoc, h6]
  ring

/-- The numbers `√(n² + 1)` for different `n` differ by at least `√2 - 1`. -/
theorem sqrt_two_sub_one_le_abs_sqrt_sub (m n : ℕ) (h : m ≠ n) :
    √2 - 1 ≤ |√((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1)| := by
  wlog hmn : m < n generalizing m n
  · rw [abs_sub_comm]
    exact this n m h.symm (by omega)
  have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : √((m : ℝ) ^ 2 + 1) ≤ m + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ 2 + 1 by positivity)
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h5 : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have h6 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h7 : √((m : ℝ) ^ 2 + 1) + (√2 - 1) ≤ √((n : ℝ) ^ 2 + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h8 : (√2 - 1) * √((m : ℝ) ^ 2 + 1) ≤ (√2 - 1) * (m + 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [mul_nonneg hm (sub_nonneg.mpr h6)]
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- The numbers `√(n (n + 2) + 1) = n + 1` for different `n` differ by at least `1`. -/
theorem one_le_abs_sqrt_casimir_sub (m n : ℕ) (h : m ≠ n) :
    (1 : ℝ) ≤ |√((m : ℝ) * (m + 2) + 1) - √((n : ℝ) * (n + 2) + 1)| := by
  have h1 : ∀ n : ℕ, √((n : ℝ) * (n + 2) + 1) = n + 1 := fun n ↦ by
    rw [show (n : ℝ) * (n + 2) + 1 = (n + 1) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h1, h1, add_sub_add_right_eq_sub]
  have h2 : (1 : ℤ) ≤ |(m : ℤ) - n| := Int.one_le_abs (by omega)
  exact_mod_cast h2

end ManyBody

end
