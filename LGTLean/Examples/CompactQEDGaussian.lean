/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ConstrainedTheta
import LGTLean.Gauge.Lattices.SquareTorusPoisson

/-!
# The infinite sums of the periodic Gaussian states of compact QED

The observables of the complex periodic Gaussian states of compact QED on the `L × L` torus are
averages over the integer vectors `N` on the plaquettes with `Σ_p N_p = 0` and the weight
`e^{2πiΣ_p ε_p N_p} e^{-πΣ_k |N_k|² γ_k}`. Poisson summation (`LGT.ConstrainedTheta.exists_moments`)
gives a second form, an average over the integer vectors modulo the constant ones with the weight
`e^{-πΣ_k |M_k - ε_k|² / γ_k}`. For all positive even `γ` and real `ε`:

* the second moment is `⟨|N_k|²⟩ = 1/(2πγ_k) - γ_k⁻² ⟨|M_k - ε_k|²⟩'`
  (`LGT.CompactQED.electricMean_norm_mode_sq`);
* the two printed forms of the transversal electric field on a link agree
  (`LGT.CompactQED.electricMean_field`).

**Local fix (Laplacian factor):** in the first formula the source has the additional factor
`4 - 2 cos(2πk₁/L) - 2 cos(2πk₂/L)` in the term `1/(2πγ_k)`. The printed form at `k` holds only if
this factor is one (`LGT.CompactQED.electricMean_eq_printed_iff`), and on every torus with `L ≥ 2`
it fails for some `k` (`LGT.CompactQED.exists_electricMean_ne_printed`). See
`docs/paper-gaps/bezc20_poisson_summation_electric.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 280–312 and
842–846.

## Main definitions

* `LGT.SquareTorus.fourier`, `LGT.CompactQED.hartley` — the Fourier modes and a real
  orthonormal basis.
* `LGT.CompactQED.electricMean`, `LGT.CompactQED.dualMean` — the two averages.
-/

open Complex Finset
open scoped Real ComplexConjugate

noncomputable section

open ManyBody.GaussianSum (ZeroSum)

namespace LGT

namespace CompactQED

open SquareTorus ConstrainedTheta

variable {L : ℕ} [NeZero L]

/-! ### Fourier modes -/

theorem wave_add_left (k l x : ZMod L × ZMod L) : wave (k + l) x = wave k x * wave l x := by
  rw [wave, wave, wave, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

@[simp]
theorem wave_zero_left (x : ZMod L × ZMod L) : wave 0 x = 1 := by
  simp [wave]

@[simp]
theorem wave_zero_right (k : ZMod L × ZMod L) : wave k 0 = 1 := by
  simp [wave]

theorem wave_neg_left (k x : ZMod L × ZMod L) : wave (-k) x = conj (wave k x) := by
  rw [wave, wave, ← AddChar.map_neg_eq_conj]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem wave_neg_right (k x : ZMod L × ZMod L) : wave k (-x) = conj (wave k x) := by
  rw [wave_comm, wave_neg_left, wave_comm]

theorem sum_wave_mul_conj (k l : ZMod L × ZMod L) :
    ∑ x, wave k x * conj (wave l x) = if k = l then (L : ℂ) ^ 2 else 0 := by
  simp only [← wave_neg_left, ← wave_add_left, sum_wave_right, ← sub_eq_add_neg, sub_eq_zero]

theorem mode_sub (x y : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun p ↦ x p - y p) k = SquareTorus.fourier x k - SquareTorus.fourier y k :=
        by
  simp only [SquareTorus.fourier, mul_sub, sum_sub_distrib]

/-- The mode at `-k` of a real vector is the complex conjugate of the mode at `k`. -/
theorem conj_mode (x : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    conj (SquareTorus.fourier (fun p ↦ (x p : ℂ)) k) = SquareTorus.fourier (fun p ↦ (x p : ℂ)) (-k)
        := by
  simp only [SquareTorus.fourier, map_mul, map_inv₀, map_natCast, map_sum, wave_neg_left,
      conj_ofReal]

/-- The real Fourier modes, `v_k(p) = L⁻¹ (cos p·k + sin p·k)`. -/
def hartley (k p : ZMod L × ZMod L) : ℝ :=
  (L : ℝ)⁻¹ * ((wave k p).re + (wave k p).im)

theorem hartley_comm (k p : ZMod L × ZMod L) : hartley k p = hartley p k := by
  rw [hartley, hartley, wave_comm]

theorem sum_hartley_mul (k l : ZMod L × ZMod L) :
    ∑ p, hartley k p * hartley l p = if k = l then 1 else 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h : ∀ p, hartley k p * hartley l p = ((L : ℝ) ^ 2)⁻¹ *
      ((wave k p * conj (wave l p)).re + (wave (k + l) p).im) := fun p ↦ by
    rw [hartley, hartley, wave_add_left, mul_re, mul_im, conj_re, conj_im]
    ring
  simp only [h, ← mul_sum, sum_add_distrib]
  rw [← re_sum, ← im_sum, sum_wave_mul_conj, sum_wave_right]
  have h2 : (if k + l = 0 then (L : ℂ) ^ 2 else 0).im = 0 := by
    split_ifs <;> simp [← Nat.cast_pow]
  rw [h2, add_zero]
  split_ifs
  · rw [show ((L : ℂ) ^ 2).re = (L : ℝ) ^ 2 by rw [← ofReal_natCast, ← ofReal_pow, ofReal_re],
      inv_mul_cancel₀ (pow_ne_zero 2 hL)]
  · simp

theorem sum_modes {M : Type*} [AddCommMonoid M] (f : ZMod L × ZMod L → M) :
    ∑ j : {k : ZMod L × ZMod L // k ≠ 0}, f j = ∑ k ∈ univ.erase 0, f k :=
  (sum_subtype _ (by simp) f).symm

/-- The real Fourier modes other than the constant one are an orthonormal basis of the vectors of
sum zero. -/
theorem isFrame_hartley :
    IsFrame fun k : {k : ZMod L × ZMod L // k ≠ 0} ↦ hartley (k : ZMod L × ZMod L) where
  sum_sq x := by
    have h : ∑ k, (∑ p, hartley k p * x p) ^ 2 = ∑ p, x p ^ 2 := by
      have h1 : ∀ k, (∑ p, hartley k p * x p) ^ 2 =
          ∑ p, ∑ q, x p * x q * (hartley p k * hartley q k) := fun k ↦ by
        rw [sq, sum_mul_sum]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        rw [hartley_comm k p, hartley_comm k q]
        ring
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [sum_comm]
      simp only [← mul_sum, sum_hartley_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
        ite_true, sq]
    rw [sum_modes fun k ↦ (∑ p, hartley k p * x p) ^ 2, ← h, ← add_sum_erase _ _ (mem_univ 0)]
    have h0 : (∑ p, hartley (0 : ZMod L × ZMod L) p * x p) ^ 2 =
        (∑ p, x p) ^ 2 / Fintype.card (ZMod L × ZMod L) := by
      simp only [hartley, wave_zero_left, one_re, one_im, add_zero, mul_one, ← mul_sum,
        Fintype.card_prod, ZMod.card, Nat.cast_mul]
      field_simp
    rw [h0]
    ring
  orthonormal i j := by
    rw [sum_hartley_mul]
    simp only [Subtype.ext_iff]

/-- The real form of the pairing of two vectors at the momenta `±k`. -/
theorem mode_mul_mode_neg (x y : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L) :
    (SquareTorus.fourier x k * SquareTorus.fourier y (-k) + SquareTorus.fourier x (-k) *
        SquareTorus.fourier y k) / 2 =
            
      (dot (hartley k) x * dot (hartley k) y +
        dot (hartley (-k)) x * dot (hartley (-k)) y) / 2 := by
  have h1 : ∀ z : ZMod L × ZMod L → ℂ, SquareTorus.fourier z k = (L : ℂ)⁻¹ *
      (∑ p, ((wave k p).re : ℂ) * z p + I * ∑ p, ((wave k p).im : ℂ) * z p) := fun z ↦ by
    rw [SquareTorus.fourier, mul_sum _ _ I, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p _ ↦ ?_
    conv_lhs => rw [← re_add_im (wave k p)]
    ring
  have h2 : ∀ z : ZMod L × ZMod L → ℂ, SquareTorus.fourier z (-k) = (L : ℂ)⁻¹ *
      (∑ p, ((wave k p).re : ℂ) * z p - I * ∑ p, ((wave k p).im : ℂ) * z p) := fun z ↦ by
    rw [SquareTorus.fourier, mul_sum _ _ I, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun p _ ↦ ?_
    rw [wave_neg_left]
    conv_lhs => rw [← re_add_im (conj (wave k p)), conj_re, conj_im]
    push_cast
    ring
  have h3 : ∀ z : ZMod L × ZMod L → ℂ, dot (hartley k) z = (L : ℂ)⁻¹ *
      (∑ p, ((wave k p).re : ℂ) * z p + ∑ p, ((wave k p).im : ℂ) * z p) := fun z ↦ by
    rw [dot, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [hartley]
    push_cast
    ring
  have h4 : ∀ z : ZMod L × ZMod L → ℂ, dot (hartley (-k)) z = (L : ℂ)⁻¹ *
      (∑ p, ((wave k p).re : ℂ) * z p - ∑ p, ((wave k p).im : ℂ) * z p) := fun z ↦ by
    rw [dot, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [hartley, wave_neg_left, conj_re, conj_im]
    push_cast
    ring
  rw [h1, h2, h1, h2, h3, h3, h4, h4]
  linear_combination (-(L : ℂ)⁻¹ ^ 2 * (∑ p, ((wave k p).im : ℂ) * x p) *
    (∑ p, ((wave k p).im : ℂ) * y p)) * I_sq

theorem mode_mul_mode_neg_self (x : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier x k * SquareTorus.fourier x (-k) = (dot (hartley k) x ^ 2 + dot (hartley
        (-k)) x ^ 2) / 2 := by
  have h := mode_mul_mode_neg x x k
  linear_combination h

/-- For a real vector the product of the modes at `±k` is `|x_k|²`. -/
theorem mode_mul_mode_neg_ofReal (x : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun p ↦ (x p : ℂ)) k * SquareTorus.fourier (fun p ↦ (x p : ℂ)) (-k) =
      ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← conj_mode, mul_conj, normSq_eq_norm_sq]

/-- A sum over the modes with an even coefficient may be computed with the real modes. -/
theorem sum_mode_mul_mode_neg {c : ZMod L × ZMod L → ℂ} (hc : ∀ k, c (-k) = c k)
    (x y : ZMod L × ZMod L → ℂ) :
    ∑ k ∈ univ.erase 0, c k * ((SquareTorus.fourier x k * SquareTorus.fourier y (-k) +
        SquareTorus.fourier x (-k) * SquareTorus.fourier y k) / 2) =
      ∑ k ∈ univ.erase 0, c k * (dot (hartley k) x * dot (hartley k) y) := by
  have h : ∑ k ∈ univ.erase 0, c k * (dot (hartley (-k)) x * dot (hartley (-k)) y) =
      ∑ k ∈ univ.erase 0, c k * (dot (hartley k) x * dot (hartley k) y) :=
    sum_equiv (Equiv.neg _) (by simp) fun k _ ↦ by rw [Equiv.neg_apply, hc]
  simp only [mode_mul_mode_neg, mul_div_assoc', mul_add, ← sum_div, sum_add_distrib, h]
  ring

theorem sum_mode_mul_mode_neg_self {c : ZMod L × ZMod L → ℂ} (hc : ∀ k, c (-k) = c k)
    (x : ZMod L × ZMod L → ℂ) :
    ∑ k ∈ univ.erase 0, c k * (SquareTorus.fourier x k * SquareTorus.fourier x (-k)) =
      ∑ k ∈ univ.erase 0, c k * dot (hartley k) x ^ 2 := by
  have h := sum_mode_mul_mode_neg hc x x
  simp only [← sq] at h
  rw [← h]
  exact sum_congr rfl fun k _ ↦ by ring

/-! ### The two sums in terms of the modes -/

/-- The real modes other than the constant one. -/
abbrev frame (L : ℕ) [NeZero L] (k : {k : ZMod L × ZMod L // k ≠ 0}) : ZMod L × ZMod L → ℝ :=
  hartley (k : ZMod L × ZMod L)

/-- The coefficients of the modes other than the constant one. -/
abbrev coeff (γ : ZMod L × ZMod L → ℝ) (k : {k : ZMod L × ZMod L // k ≠ 0}) : ℝ :=
  γ k

theorem high_eq {γ : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k) (ε : ZMod L × ZMod L → ℂ)
    (N : ZMod L × ZMod L → ℤ) :
    high (frame L) (coeff γ) ε N = cexp (2 * π * I * ∑ p, ε p * N p -
      π * ∑ k ∈ univ.erase 0, γ k * (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k *
        SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k))) := by
  rw [high, sum_mode_mul_mode_neg_self (c := fun k ↦ (γ k : ℂ)) (fun k ↦ by rw [hγ]),
    ← sum_modes]

theorem low_eq {γ : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k) (ε : ZMod L × ZMod L → ℂ)
    (M : ZMod L × ZMod L → ℤ) :
    low (frame L) (coeff γ) ε M = cexp (-π * ∑ k ∈ univ.erase 0,
      SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k * SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε
          p) (-k) / γ k) := by
  have h := sum_mode_mul_mode_neg_self (c := fun k ↦ (γ k : ℂ)⁻¹) (fun k ↦ by rw [hγ])
    fun p ↦ (M p : ℂ) - ε p
  rw [low, sum_modes fun k ↦ dot (hartley k) (fun p ↦ (M p : ℂ) - ε p) ^ 2 / (γ k : ℂ)]
  simp only [inv_mul_eq_div] at h
  rw [h]

/-- Polarized Parseval identity for a vector of sum zero. -/
theorem sum_dot_mul_dot (x : ZMod L × ZMod L → ℂ) {y : ZMod L × ZMod L → ℂ} (hy : ∑ p, y p = 0) :
    ∑ k ∈ univ.erase 0, dot (hartley k) x * dot (hartley k) y = ∑ p, x p * y p := by
  have h1 := isFrame_hartley.sum_dot_sq (x + y)
  have h2 := isFrame_hartley.sum_dot_sq x
  have h3 := isFrame_hartley.sum_dot_sq y
  simp only [dot_add, Pi.add_apply, add_sq, sum_add_distrib, hy] at h1 h2 h3
  rw [← sum_modes fun k ↦ dot (hartley k) x * dot (hartley k) y]
  simp only [mul_assoc, ← mul_sum] at h1
  linear_combination (h1 - h2 - h3) / 2

/-- **The two sums and their moments in terms of the modes**, for a complex vector `ε`. Source:
arXiv:2006.10038v2, lines 261–312. -/
theorem exists_sums {γ : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ZMod L × ZMod L → ℂ,
      ∑' N : ZeroSum (ZMod L × ZMod L), high (frame L) (coeff γ) ε N =
        C * ∑' M : Based (0 : ZMod L × ZMod L), low (frame L) (coeff γ) ε M ∧
      (∀ k ≠ 0,
        ∑' N : ZeroSum (ZMod L × ZMod L), high (frame L) (coeff γ) ε N *
            (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k *
              SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) (-k)) =
          C * (1 / (2 * π * γ k) *
              ∑' M : Based (0 : ZMod L × ZMod L), low (frame L) (coeff γ) ε M -
            1 / (γ k : ℂ) ^ 2 * ∑' M : Based (0 : ZMod L × ZMod L),
              low (frame L) (coeff γ) ε M *
                (SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k *
                  SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) (-k))) ∧
        Summable (fun N : ZeroSum (ZMod L × ZMod L) ↦ high (frame L) (coeff γ) ε N *
            (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k *
              SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) (-k))) ∧
        Summable (fun M : Based (0 : ZMod L × ZMod L) ↦ low (frame L) (coeff γ) ε M *
                (SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) k *
                  SquareTorus.fourier (fun p ↦ ((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) (-k)))) ∧
      ∀ y : ZMod L × ZMod L → ℂ, ∑ p, y p = 0 →
        HasSum (fun N : ZeroSum (ZMod L × ZMod L) ↦ high (frame L) (coeff γ) ε N *
          ∑ k ∈ univ.erase 0, γ k *
            ((SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k *
                SquareTorus.fourier y (-k) +
              SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) (-k) *
                  SquareTorus.fourier y k) / 2))
          (-I * (C * ∑' M : Based (0 : ZMod L × ZMod L), low (frame L) (coeff γ) ε M *
            ∑ p, (((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) * y p)) ∧
        Summable (fun M : Based (0 : ZMod L × ZMod L) ↦ low (frame L) (coeff γ) ε M *
            ∑ p, (((M : ZMod L × ZMod L → ℤ) p : ℂ) - ε p) * y p) := by
  obtain ⟨C, hC, h⟩ := exists_moments (isFrame_hartley (L := L)) (γ := coeff γ)
    (fun k ↦ h0 _ k.property) 0
  refine ⟨C, hC, fun ε ↦ ⟨(h ε).1, fun k hk ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨-, h2, -, h4, -, h6⟩ := (h ε).2 ⟨k, hk⟩
    obtain ⟨-, m2, -, m4, -, m6⟩ := (h ε).2 ⟨-k, neg_ne_zero.mpr hk⟩
    simp only [coeff, hγ] at h2 m2
    have e1 : ∀ N : ZMod L × ZMod L → ℤ, high (frame L) (coeff γ) ε N *
        (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k)) =
        (high (frame L) (coeff γ) ε N * dot (hartley k) (fun p ↦ (N p : ℂ)) ^ 2 +
          high (frame L) (coeff γ) ε N * dot (hartley (-k)) (fun p ↦ (N p : ℂ)) ^ 2) / 2 :=
      fun N ↦ by rw [mode_mul_mode_neg_self]; ring
    have e2 : ∀ M : ZMod L × ZMod L → ℤ, low (frame L) (coeff γ) ε M *
        (SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k * SquareTorus.fourier (fun p ↦ (M p : ℂ) -
            ε p) (-k)) =
        (low (frame L) (coeff γ) ε M * dot (hartley k) (fun p ↦ (M p : ℂ) - ε p) ^ 2 +
          low (frame L) (coeff γ) ε M * dot (hartley (-k)) (fun p ↦ (M p : ℂ) - ε p) ^ 2) / 2 :=
      fun M ↦ by rw [mode_mul_mode_neg_self]; ring
    simp only [e1, e2]
    refine ⟨?_, (h4.add m4).div_const 2, (h6.add m6).div_const 2⟩
    rw [tsum_div_const, tsum_div_const, h4.tsum_add m4, h6.tsum_add m6, h2, m2]
    ring
  · have e1 : ∀ N : ZMod L × ZMod L → ℤ, high (frame L) (coeff γ) ε N *
        ∑ k ∈ univ.erase 0, γ k * ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * SquareTorus.fourier
            y (-k) +
          SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k) * SquareTorus.fourier y k) / 2) =
        ∑ k : {k : ZMod L × ZMod L // k ≠ 0}, γ k * dot (hartley k) y *
          (high (frame L) (coeff γ) ε N * dot (hartley k) (fun p ↦ (N p : ℂ))) := fun N ↦ by
      rw [sum_mode_mul_mode_neg (c := fun k ↦ (γ k : ℂ)) (fun k ↦ by rw [hγ]), mul_sum, ← sum_modes]
      exact sum_congr rfl fun k _ ↦ by ring
    have e2 : ∀ M : ZMod L × ZMod L → ℤ, low (frame L) (coeff γ) ε M *
        ∑ p, ((M p : ℂ) - ε p) * y p =
        ∑ k : {k : ZMod L × ZMod L // k ≠ 0}, dot (hartley k) y *
          (low (frame L) (coeff γ) ε M * dot (hartley k) (fun p ↦ (M p : ℂ) - ε p)) := fun M ↦ by
      rw [← sum_dot_mul_dot (fun p ↦ (M p : ℂ) - ε p) hy, mul_sum, ← sum_modes]
      exact sum_congr rfl fun k _ ↦ by ring
    simp only [e1, e2]
    have s1 := fun k : {k : ZMod L × ZMod L // k ≠ 0} ↦
      ((h ε).2 k).2.2.1.hasSum.mul_left (γ k * dot (hartley k) y)
    have s2 := fun k : {k : ZMod L × ZMod L // k ≠ 0} ↦
      ((h ε).2 k).2.2.2.2.1.hasSum.mul_left (dot (hartley k) y)
    have s3 := hasSum_sum fun k (_ : k ∈ univ) ↦ s1 k
    have s4 := hasSum_sum fun k (_ : k ∈ univ) ↦ s2 k
    refine ⟨?_, s4.summable⟩
    rw [s4.tsum_eq]
    convert s3 using 1
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [((h ε).2 k).1]
    have : (γ k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h0 _ k.property).ne'
    simp only [coeff]
    field_simp

/-! ### The averages of the source -/

/-- The weight `e^{2πi Σ_p ε_p N_p} e^{-π Σ_k |N_k|² γ_k}`. Source: arXiv:2006.10038v2, `partsum`,
lines 226–231, without the prefactor. -/
def weight (γ ε : ZMod L × ZMod L → ℝ) (N : ZMod L × ZMod L → ℤ) : ℂ :=
  cexp (2 * π * I * ∑ p, ε p * N p) *
    Real.exp (-π * ∑ k ∈ univ.erase 0, ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 * γ k)

/-- The average `⟨f⟩` over the integer vectors of sum zero. Source: arXiv:2006.10038v2,
`elinfinitesum`, lines 306–308. -/
def electricMean (γ ε : ZMod L × ZMod L → ℝ) (f : (ZMod L × ZMod L → ℤ) → ℂ) : ℂ :=
  (∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N * f N) /
    ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N

/-- The weight `e^{-π Σ_{k ≠ 0} |M_k - ε_k|² / γ_k}`. Source: arXiv:2006.10038v2, lines 275–278. -/
def dualWeight (γ ε : ZMod L × ZMod L → ℝ) (M : ZMod L × ZMod L → ℤ) : ℝ :=
  Real.exp (-π * ∑ k ∈ univ.erase 0, ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 / γ k)

/-- The average over the integer vectors modulo the constant ones, represented by the vectors that
vanish at the origin. Source: arXiv:2006.10038v2, lines 280–291. -/
def dualMean (γ ε : ZMod L × ZMod L → ℝ) (f : (ZMod L × ZMod L → ℤ) → ℝ) : ℝ :=
  (∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M * f M) /
    ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M

variable {γ : ZMod L × ZMod L → ℝ}

theorem high_ofReal (hγ : ∀ k, γ (-k) = γ k) (ε : ZMod L × ZMod L → ℝ)
    (N : ZMod L × ZMod L → ℤ) :
    high (frame L) (coeff γ) (fun p ↦ (ε p : ℂ)) N = weight γ ε N := by
  have h : ∀ k, SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * SquareTorus.fourier (fun p ↦ (N p : ℂ))
      (-k) =
      ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    simpa using mode_mul_mode_neg_ofReal (fun p ↦ (N p : ℝ)) k
  rw [high_eq hγ, weight, ofReal_exp, ← Complex.exp_add]
  simp only [h]
  congr 1
  push_cast
  rw [sub_eq_add_neg, neg_mul]
  congr 3
  exact sum_congr rfl fun k _ ↦ by ring

theorem low_ofReal (hγ : ∀ k, γ (-k) = γ k) (ε : ZMod L × ZMod L → ℝ)
    (M : ZMod L × ZMod L → ℤ) :
    low (frame L) (coeff γ) (fun p ↦ (ε p : ℂ)) M = dualWeight γ ε M := by
  have h : ∀ k, SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k * SquareTorus.fourier (fun p ↦ (M p
      : ℂ) - ε p) (-k) =
      ((‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    simpa using mode_mul_mode_neg_ofReal (fun p ↦ (M p : ℝ) - ε p) k
  rw [low_eq hγ, dualWeight, ofReal_exp]
  simp only [h]
  push_cast
  rfl

theorem dualWeight_pos (γ ε : ZMod L × ZMod L → ℝ) (M : ZMod L × ZMod L → ℤ) :
    0 < dualWeight γ ε M :=
  Real.exp_pos _

theorem summable_dualWeight (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) :
    Summable fun M : Based (0 : ZMod L × ZMod L) ↦ dualWeight γ ε M := by
  have h := summable_low (isFrame_hartley (L := L)) (γ := coeff γ) (fun k ↦ h0 _ k.property)
    (fun p ↦ (ε p : ℂ)) 0
  exact Complex.summable_ofReal.mp (h.congr fun M ↦ low_ofReal hγ ε M)

theorem tsum_dualWeight_pos (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) : 0 < ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M :=
  (summable_dualWeight hγ h0 ε).tsum_pos (fun _ ↦ (dualWeight_pos _ _ _).le) ⟨0, rfl⟩
    (dualWeight_pos _ _ _)

/-- **The electric average in the dual form**: for positive even `γ`, real `ε` and `k ≠ 0`,
`⟨|N_k|²⟩ = 1/(2πγ_k) - γ_k⁻² ⟨|M_k - ε_k|²⟩'`.

**Local fix (Laplacian factor):** arXiv:2006.10038v2, `elinfinitesum`, lines 306–312, has the
additional factor `4 - 2 cos(2πk₁/L) - 2 cos(2πk₂/L)` in the first term; see
`docs/paper-gaps/bezc20_poisson_summation_electric.tex`. -/
theorem electricMean_norm_mode_sq (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    electricMean γ ε (fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) =
      ((1 / (2 * π * γ k) - 1 / γ k ^ 2 *
        dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := exists_sums hγ h0
  obtain ⟨h1, h2, -⟩ := h fun p ↦ (ε p : ℂ)
  obtain ⟨h2, -, -⟩ := h2 k hk
  have e1 : ∀ N : ZMod L × ZMod L → ℤ, SquareTorus.fourier (fun p ↦ (N p : ℂ)) k *
      SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k) =
      ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) := fun N ↦ by
    simpa using mode_mul_mode_neg_ofReal (fun p ↦ (N p : ℝ)) k
  have e2 : ∀ M : ZMod L × ZMod L → ℤ, SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k *
      SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) (-k) =
      ((‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 : ℝ) : ℂ) := fun M ↦ by
    simpa using mode_mul_mode_neg_ofReal (fun p ↦ (M p : ℝ) - ε p) k
  simp only [e1, e2, high_ofReal hγ, low_ofReal hγ, ← ofReal_mul, ← ofReal_tsum] at h1 h2
  have hZ := (tsum_dualWeight_pos hγ h0 ε).ne'
  have hZ' := ofReal_ne_zero.mpr hZ
  have hC' := ofReal_ne_zero.mpr hC.ne'
  rw [electricMean, h1, h2, dualMean]
  push_cast at hZ' ⊢
  field_simp

/-- The printed form of the electric average, `elinfinitesum` of arXiv:2006.10038v2, lines 309–312,
holds at the momentum `k` if and only if `4 - 2 cos(2πk₁/L) - 2 cos(2πk₂/L) = 1`. -/
theorem electricMean_eq_printed_iff (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    electricMean γ ε (fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)) =
      ((1 / (2 * π * γ k) * symbol k - 1 / γ k ^ 2 *
        dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 : ℝ) : ℂ) ↔
            symbol k = 1 := by
  have h1 := h0 k hk
  have h2 := Real.pi_pos
  have h3 : 1 / (2 * π * γ k) ≠ 0 := by positivity
  rw [electricMean_norm_mode_sq hγ h0 ε hk, ofReal_inj, sub_left_inj, eq_comm,
    mul_eq_left₀ h3]

/-- **The printed form of the electric average is false on every torus** with `L ≥ 2`: for all
positive even `γ` and all real `ε` it fails at some momentum. -/
theorem exists_electricMean_ne_printed (hL : 2 ≤ L) (hγ : ∀ k, γ (-k) = γ k)
    (h0 : ∀ k ≠ 0, 0 < γ k) (ε : ZMod L × ZMod L → ℝ) :
    ∃ k ≠ 0, electricMean γ ε (fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ))
        ≠
      ((1 / (2 * π * γ k) * symbol k - 1 / γ k ^ 2 *
        dualMean γ ε fun M ↦ ‖SquareTorus.fourier (fun p ↦ (M p : ℂ) - ε p) k‖ ^ 2 : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : ((1, 0) : ZMod L × ZMod L) ≠ 0 := by simp [Prod.ext_iff]
  have h2 : ((1, 1) : ZMod L × ZMod L) ≠ 0 := by simp [Prod.ext_iff]
  have h3 : symbol ((1, 1) : ZMod L × ZMod L) = 2 * symbol ((1, 0) : ZMod L × ZMod L) := by
    simp [symbol]
    ring
  by_cases h : symbol ((1, 0) : ZMod L × ZMod L) = 1
  · refine ⟨_, h2, fun h4 ↦ ?_⟩
    rw [electricMean_eq_printed_iff hγ h0 ε h2, h3, h] at h4
    norm_num at h4
  · exact ⟨_, h1, fun h4 ↦ h ((electricMean_eq_printed_iff hγ h0 ε h1).mp h4)⟩

/-! ### The electric field -/

/-- **The transversal electric field in the dual form**: for two plaquettes `p` and `q`,
`⟨sin(2πΣεN) L⁻¹ Σ_k γ_k Re(N_k (e^{-ik·p} - e^{-ik·q}))⟩ = ε_p - ε_q + ⟨M_q - M_p⟩'`.
Source: arXiv:2006.10038v2, lines 844–846, for `q = p - e₂`. -/
theorem electricMean_field (hγ : ∀ k, γ (-k) = γ k) (h0 : ∀ k ≠ 0, 0 < γ k)
    (ε : ZMod L × ZMod L → ℝ) (p q : ZMod L × ZMod L) :
    (∑' N : ZeroSum (ZMod L × ZMod L), Real.sin (2 * π * ∑ p, ε p * (N : ZMod L × ZMod L → ℤ) p) *
        Real.exp (-π * ∑ k ∈ univ.erase 0,
          ‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2 * γ k) *
        ((L : ℝ)⁻¹ * ∑ k ∈ univ.erase 0, γ k *
          (SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k *
            (conj (wave k p) - conj (wave k q))).re) : ℝ) /
      ∑' N : ZeroSum (ZMod L × ZMod L), weight γ ε N =
    ((ε p - ε q + dualMean γ ε fun M ↦ (M q : ℝ) - M p : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := exists_sums hγ h0
  obtain ⟨h1, -, h2⟩ := h fun p ↦ (ε p : ℂ)
  let y : ZMod L × ZMod L → ℂ := Pi.single p 1 - Pi.single q 1
  have hy : ∑ x, y x = 0 := by simp [y, sum_sub_distrib]
  have hy1 : ∀ x : ZMod L × ZMod L → ℂ, ∑ i, x i * y i = x p - x q := fun x ↦ by
    simp [y, mul_sub, sum_sub_distrib, Pi.single_apply]
  have hy2 : ∀ k, SquareTorus.fourier y k = (L : ℂ)⁻¹ * (wave k p - wave k q) := fun k ↦ by rw
      [SquareTorus.fourier, hy1]
  obtain ⟨h3, h4⟩ := h2 y hy
  -- the terms of the first sum
  have e1 : ∀ N : ZMod L × ZMod L → ℤ, ∑ k ∈ univ.erase 0, (γ k : ℂ) *
      ((SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * SquareTorus.fourier y (-k) + SquareTorus.fourier
          (fun p ↦ (N p : ℂ)) (-k) * SquareTorus.fourier y k) / 2) =
      (((L : ℝ)⁻¹ * ∑ k ∈ univ.erase 0, γ k *
        (SquareTorus.fourier (fun p ↦ (N p : ℂ)) k * (conj (wave k p) - conj (wave k q))).re : ℝ) :
            ℂ) :=
    fun N ↦ by
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      have h5 : SquareTorus.fourier (fun p ↦ (N p : ℂ)) (-k) = conj (SquareTorus.fourier (fun p ↦ (N
          p : ℂ)) k) := by
        simpa using (conj_mode (fun p ↦ (N p : ℝ)) k).symm
      rw [hy2, hy2, h5, wave_neg_left, wave_neg_left, re_eq_add_conj]
      simp only [map_mul, map_sub, conj_conj]
      ring
  simp only [e1, high_ofReal hγ, low_ofReal hγ, hy1] at h1 h3 h4
  have e2 : ∀ M : ZMod L × ZMod L → ℤ, (dualWeight γ ε M : ℂ) *
      ((M p : ℂ) - ε p - ((M q : ℂ) - ε q)) =
      ((dualWeight γ ε M * ((M p : ℝ) - ε p - ((M q : ℝ) - ε q)) : ℝ) : ℂ) := fun M ↦ by
    push_cast; rfl
  simp only [e2, ← ofReal_tsum] at h1 h3 h4
  have hs := Complex.summable_ofReal.mp h4
  have h5 := imCLM.hasSum h3
  have e3 : ∀ (N : ZMod L × ZMod L → ℤ) (x : ℝ), (weight γ ε N * x).im =
      Real.sin (2 * π * ∑ p, ε p * N p) *
        Real.exp (-π * ∑ k ∈ univ.erase 0, ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 * γ k) *
            x :=
    fun N x ↦ by
      rw [im_mul_ofReal, weight, im_mul_ofReal, show (2 * π * I * ((∑ p, ε p * N p : ℝ) : ℂ)) =
        ((2 * π * ∑ p, ε p * N p : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im]
  simp only [imCLM_apply, e3] at h5
  have h6 : (-I * ((C : ℂ) * ((∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M *
      (((M : ZMod L × ZMod L → ℤ) p : ℝ) - ε p -
        (((M : ZMod L × ZMod L → ℤ) q : ℝ) - ε q)) : ℝ) : ℂ))).im =
      C * ((ε p - ε q) * ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M +
        ∑' M : Based (0 : ZMod L × ZMod L), dualWeight γ ε M *
          (((M : ZMod L × ZMod L → ℤ) q : ℝ) - (M : ZMod L × ZMod L → ℤ) p)) := by
    have hd := (summable_dualWeight hγ h0 ε).mul_left (ε p - ε q)
    have e4 : ∀ M : ZMod L × ZMod L → ℤ, dualWeight γ ε M * ((M q : ℝ) - M p) =
        -(dualWeight γ ε M * ((M p : ℝ) - ε p - ((M q : ℝ) - ε q))) -
          (ε p - ε q) * dualWeight γ ε M := fun M ↦ by ring
    simp only [e4]
    rw [hs.neg.tsum_sub hd, tsum_neg, tsum_mul_left, ← ofReal_mul, neg_mul, neg_im, I_mul_im,
      ofReal_re]
    ring
  rw [h6] at h5
  have hZ := (tsum_dualWeight_pos hγ h0 ε).ne'
  rw [h5.tsum_eq, h1, dualMean, ← ofReal_mul, ← ofReal_div, mul_div_mul_left _ _ hC.ne', add_div,
    mul_div_cancel_right₀ _ hZ]

end CompactQED

end LGT
