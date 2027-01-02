/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier modes of the translates of an observable

Let `Ω` be a finite set, the configurations of a spin system, and `ψ` a vector in `ℓ²(Ω)`. A
bounded function `f` on `Ω` acts on `ψ` as a multiplication operator; the resulting vector
`x ↦ f(x) ψ(x)` is `trial ψ f`. Let `T` be a permutation of `Ω`, a lattice translation, with
`ψ ∘ T = ψ`, and let `B_j`, `j ∈ ℤ/N`, be functions with `B_j ∘ T = B_{j+1}`. Their Fourier modes
are

`mode B p = N⁻¹ ∑_j exp (-2πi j p / N) B_j`, `p ∈ ℤ/N`,

and `mode B p ∘ T = exp (2πi p / N) · mode B p`. The vectors `trial ψ (mode B p)` with different
momenta `p` are orthogonal.

The main estimate concerns a vector `y`. Suppose that `‖trial ψ (mode B p)‖² ≤ q` for every `p`
with `R |exp (2πi p / N) - 1| < 1`, that is, for small momenta. Then

`E_j |⟨y, B_j ψ⟩|² ≤ q ‖y‖² + R² E_j |⟨y, B_{j+1} ψ⟩ - ⟨y, B_j ψ⟩|²`,

where `E_j` is the mean over `j ∈ ℤ/N`. By Parseval's identity the left side is a sum over
momenta. For the small ones one uses Bessel's inequality, and the other ones are bounded by the
first difference, since there `1 ≤ R |exp (2πi p / N) - 1|`.

In the application to a winding string, `N` is twice the length of the spatial torus, as a
translation once around the torus reverses all spins of the signed Ising dual.

## Main definitions

* `LGT.Winding.trial`: a multiplication operator applied to a vector.
* `LGT.Winding.mode`: the Fourier modes of a family of functions.

## Main results

* `LGT.Winding.inner_trial_eq_zero`: orthogonality of different momenta.
* `LGT.Winding.mean_inner_sq_le`: the estimate displayed above.
-/

open Finset AddChar
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {N : ℕ} [NeZero N] {Ω : Type*}

/-- Parseval's identity on `ℤ/N`, with the normalized mean on both sides of the transform. -/
theorem parseval (f : ZMod N → ℂ) :
    (𝔼 j, ‖f j‖ ^ 2) = ∑ p, ‖𝔼 j, ZMod.stdAddChar (-(j * p)) * f j‖ ^ 2 := by
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  have hχ (i j : ZMod N) :
      ∑ p, χ (-(i * p)) * conj (χ (-(j * p))) = if i = j then (N : ℂ) else 0 := by
    simp only [← map_neg_eq_conj, neg_neg, ← map_add_eq_mul, ← neg_mul, ← add_mul]
    by_cases h : i = j
    · simp [h, ZMod.card]
    rw [ite_eq_right h]
    have hn : -i + j ≠ 0 := fun h' ↦ h (by linear_combination -h')
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hn)
  have hs : ∑ p, (∑ i, χ (-(i * p)) * f i) * conj (∑ j, χ (-(j * p)) * f j) =
      (N : ℂ) * ∑ i, f i * conj (f i) := by
    simp only [map_sum, map_mul, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [show ∀ p j, χ (-(i * p)) * f i * (conj (χ (-(j * p))) * conj (f j)) =
      χ (-(i * p)) * conj (χ (-(j * p))) * (f i * conj (f j)) by intros; ring]
    simp only [← sum_mul, hχ, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  apply Complex.ofReal_injective
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, map_div₀, map_natCast, ← sum_div]
  rw [hs]
  field_simp

private theorem bessel {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    {v : ι → E} [Nonempty ι] (h : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    {q : ℝ} (hm : ∀ i, ‖v i‖ ^ 2 ≤ q) (x : E) :
    (∑ i, ‖⟪x, v i⟫_ℂ‖ ^ 2) ≤ q * ‖x‖ ^ 2 := by
  let w := ∑ i, ⟪v i, x⟫_ℂ • v i
  have hw (i) : ⟪v i, w⟫_ℂ = ⟪v i, x⟫_ℂ * ⟪v i, v i⟫_ℂ := by
    unfold w
    rw [inner_sum, sum_eq_single i, inner_smul_right]
    · intro j _ hj
      rw [inner_smul_right, h (Ne.symm hj), mul_zero]
    · simp
  have hn : ‖w‖ ^ 2 = ∑ i, ‖⟪x, v i⟫_ℂ‖ ^ 2 * ‖v i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← show ⟪w, w⟫_ℂ = (‖w‖ : ℂ) ^ 2 from inner_self_eq_norm_sq_to_K _,
      Complex.ofReal_sum]
    conv_lhs => lhs; change ∑ i, ⟪v i, x⟫_ℂ • v i
    rw [sum_inner]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, hw, ← mul_assoc, inner_conj_symm, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inner_conj_symm,
      Complex.ofReal_pow]
    rfl
  have hx : ⟪x, w⟫_ℂ = ((∑ i, ‖⟪x, v i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    unfold w
    rw [inner_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_comm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      inner_conj_symm]
  let S := ∑ i, ‖⟪x, v i⟫_ℂ‖ ^ 2
  have hi : S ≤ ‖x‖ * ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) x w
    rwa [hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  have hq : ‖w‖ ^ 2 ≤ S * q := by
    rw [hn, show S = _ from rfl, sum_mul]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (by positivity)
  have he : S ^ 2 ≤ S * (q * ‖x‖ ^ 2) := calc
    _ ≤ (‖x‖ * ‖w‖) ^ 2 := by gcongr
    _ ≤ ‖x‖ ^ 2 * (S * q) := by rw [mul_pow]; gcongr
    _ = _ := by ring
  by_cases hs : 0 < S
  · exact (mul_le_mul_iff_right₀ hs).mp (by rwa [← sq])
  have hs' : S = 0 := le_antisymm (not_lt.mp hs) (by unfold S; positivity)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hs'.le.trans (mul_nonneg ((sq_nonneg _).trans (hm i)) (sq_nonneg _))


/-- The Fourier mode `N⁻¹ ∑_j exp (-2πi j p / N) B_j` of a family `B` of functions indexed by
`ℤ/N`. -/
def mode (B : ZMod N → Ω → ℂ) (p : ZMod N) (x : Ω) : ℂ :=
  𝔼 j, ZMod.stdAddChar (-(j * p)) * B j x

/-- The vector `x ↦ f(x) ψ(x)`, obtained by applying the multiplication operator of `f` to `ψ`. -/
def trial (ψ : EuclideanSpace ℂ Ω) (f : Ω → ℂ) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 fun x ↦ f x * ψ x

@[simp] theorem trial_apply (ψ : EuclideanSpace ℂ Ω) (f : Ω → ℂ) (x : Ω) :
    trial ψ f x = f x * ψ x := rfl

variable {B : ZMod N → Ω → ℂ} {T : Equiv.Perm Ω} {U : Ω → Ω}

/-- If `B_j ∘ T = B_{j+1}`, the mode of momentum `p` is multiplied by `exp (2πi p / N)` under `T`.
-/
theorem mode_translate (h : ∀ j x, B j (T x) = B (j + 1) x) (p : ZMod N) (x : Ω) :
    mode B p (T x) = ZMod.stdAddChar p * mode B p x := by
  rw [mode, mode, mul_expect]
  apply Fintype.expect_equiv (Equiv.addRight 1)
  intro j
  rw [show Equiv.addRight 1 j = j + 1 from rfl, h, ← mul_assoc, ← map_add_eq_mul,
    show p + -((j + 1) * p) = -(j * p) by ring]

theorem mode_odd (h : ∀ j x, B j (U x) = -B j x) (p : ZMod N) (x : Ω) :
    mode B p (U x) = - mode B p x := by
  simp only [mode, h, mul_neg, expect_neg_distrib]

/-- The change of a Fourier mode between two configurations is at most the mean over `j` of the
change of `B_j`. -/
theorem norm_mode_sub_le (p : ZMod N) (x y : Ω) :
    ‖mode B p x - mode B p y‖ ≤ 𝔼 j, ‖B j x - B j y‖ := by
  simp only [mode, ← expect_sub_distrib, ← mul_sub]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun j _ ↦ by
    rw [norm_mul, AddChar.norm_apply, one_mul])

/-- Parseval's identity for the first difference `f(j+1) - f(j)` on `ℤ/N`: each mode is multiplied
by `exp (2πi p / N) - 1`. -/
theorem parseval_step (f : ZMod N → ℂ) :
    (𝔼 j, ‖f (j + 1) - f j‖ ^ 2) = ∑ p,
      ‖(ZMod.stdAddChar p - 1) * (𝔼 j, ZMod.stdAddChar (-(j * p)) * f j)‖ ^ 2 := by
  rw [parseval]
  refine sum_congr rfl fun p _ ↦ ?_
  have h : (𝔼 j, ZMod.stdAddChar (-(j * p)) * f (j + 1)) =
      ZMod.stdAddChar p * (𝔼 j, ZMod.stdAddChar (-(j * p)) * f j) := by
    rw [mul_expect]
    apply Fintype.expect_equiv (Equiv.addRight 1)
    intro j
    rw [show Equiv.addRight 1 j = j + 1 from rfl, ← mul_assoc, ← map_add_eq_mul,
      show p + -((j + 1) * p) = -(j * p) by ring]
  simp only [mul_sub, expect_sub_distrib, sub_mul, one_mul, h]

variable [Fintype Ω] {ψ : EuclideanSpace ℂ Ω}

/-- `‖trial ψ f‖² = ∑_x |ψ(x)|² |f(x)|²`. -/
theorem norm_trial_sq (ψ : EuclideanSpace ℂ Ω) (f : Ω → ℂ) :
    ‖trial ψ f‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 * ‖f x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun x _ ↦ by rw [trial_apply, norm_mul, mul_pow, mul_comm]

/-- Let `ψ` be invariant under `T`, and let `f` and `g` be multiplied by `z` and `w` under `T`,
with `|z| = 1` and `z ≠ w`. Then `trial ψ f` and `trial ψ g` are orthogonal. -/
theorem inner_trial_eq_zero (hT : ∀ x, ψ (T x) = ψ x)
    {f g : Ω → ℂ} {z w : ℂ} (hf : ∀ x, f (T x) = z * f x)
    (hg : ∀ x, g (T x) = w * g x) (hz : ‖z‖ = 1) (hne : z ≠ w) :
    ⟪trial ψ f, trial ψ g⟫_ℂ = 0 := by
  let c := ⟪trial ψ f, trial ψ g⟫_ℂ
  have he : z * c = w * c := by
    unfold c
    rw [PiLp.inner_apply, mul_sum, mul_sum]
    refine Fintype.sum_equiv T.symm _ _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := T.surjective x
    simp only [Equiv.symm_apply_apply, RCLike.inner_apply, trial_apply, hT, hf, hg, map_mul]
    have hz' : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    calc
      _ = (z * conj z) * (w * (g x * ψ x * (conj (f x) * conj (ψ x)))) := by ring
      _ = _ := by rw [hz', one_mul]
  exact (mul_eq_zero.mp (show (z - w) * c = 0 by rw [sub_mul, he, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

/-- The Fourier mode of the numbers `⟨y, B_j ψ⟩` is `⟨y, (mode B p) ψ⟩`. -/
theorem inner_mode (y : EuclideanSpace ℂ Ω) (p : ZMod N) :
      (𝔼 j, ZMod.stdAddChar (-(j * p)) * ⟪y, trial ψ (B j)⟫_ℂ) =
        ⟪y, trial ψ (mode B p)⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, trial_apply, mode, mul_sum, expect_sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [expect_mul, mul_assoc]

/-- Let `v_p` be finitely many orthogonal vectors and `z_p` complex numbers, with `‖v_p‖² ≤ q`
whenever `R |z_p| < 1`. Then `∑_p |⟨y, v_p⟩|² ≤ q ‖y‖² + R² ∑_p |z_p ⟨y, v_p⟩|²`. -/
theorem orthogonal_low_sum {K : Type*} [Fintype K] [Nonempty K]
    {v : K → EuclideanSpace ℂ Ω} (z : K → ℂ)
    (ho : Pairwise fun p q ↦ ⟪v p, v q⟫_ℂ = 0)
    {R q : ℝ} (hq : 0 ≤ q) (hm : ∀ p, R * ‖z p‖ < 1 → ‖v p‖ ^ 2 ≤ q)
    (y : EuclideanSpace ℂ Ω) :
    (∑ p, ‖⟪y, v p⟫_ℂ‖ ^ 2) ≤ q * ‖y‖ ^ 2 +
      R ^ 2 * ∑ p, ‖z p * ⟪y, v p⟫_ℂ‖ ^ 2 := by
  let w (p : K) := if R * ‖z p‖ < 1 then v p else 0
  have hw : Pairwise fun p p' ↦ ⟪w p, w p'⟫_ℂ = 0 := by
    intro p p' h
    unfold w
    split_ifs <;> simp [ho h]
  have hw' (p) : ‖w p‖ ^ 2 ≤ q := by
    unfold w
    split_ifs with h
    · exact hm p h
    simpa using hq
  refine le_trans ?_ (add_le_add_left (bessel hw hw' y) _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  unfold w
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  rw [inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_mul,
    mul_pow, ← mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (not_lt.mp h))

/-- Let `ψ` be invariant under `T`, `B_j ∘ T = B_{j+1}`, and `‖(mode B p) ψ‖² ≤ q` for every `p`
with `R |exp (2πi p / N) - 1| < 1`. Then for every vector `y` the mean over `j` of `|⟨y, B_j ψ⟩|²`
is at most `q ‖y‖²` plus `R²` times the mean of `|⟨y, B_{j+1} ψ⟩ - ⟨y, B_j ψ⟩|²`. -/
theorem mean_inner_sq_le (hT : ∀ x, ψ (T x) = ψ x)
    (hB : ∀ j x, B j (T x) = B (j + 1) x) {R q : ℝ} (hq : 0 ≤ q)
    (hm : ∀ p, R * ‖ZMod.stdAddChar p - 1‖ < 1 → ‖trial ψ (mode B p)‖ ^ 2 ≤ q)
    (y : EuclideanSpace ℂ Ω) :
    (𝔼 j, ‖⟪y, trial ψ (B j)⟫_ℂ‖ ^ 2) ≤ q * ‖y‖ ^ 2 +
      R ^ 2 * 𝔼 j, ‖⟪y, trial ψ (B (j + 1))⟫_ℂ - ⟪y, trial ψ (B j)⟫_ℂ‖ ^ 2 := by
  have ho : Pairwise fun p q ↦ ⟪trial ψ (mode B p), trial ψ (mode B q)⟫_ℂ = 0 := by
    intro p q hpq
    exact inner_trial_eq_zero hT (mode_translate hB p) (mode_translate hB q)
      (AddChar.norm_apply _ _) (ZMod.injective_stdAddChar.ne hpq)
  rw [parseval, parseval_step (fun j ↦ ⟪y, trial ψ (B j)⟫_ℂ)]
  simp_rw [inner_mode]
  exact orthogonal_low_sum (fun p ↦ ZMod.stdAddChar p - 1) ho hq hm y

end LGT.Winding
