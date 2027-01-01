/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDGaussian
import LGTLean.Examples.GaussianOverlap

/-!
# The Gram matrix of the periodic Gaussian states of compact QED

The complex Gaussian state with the parameters `γ_k = γ_k^R + iγ_k^I` on the plaquettes of the
`L × L` torus (`LGT.CompactQED.gaussian`) is made periodic by summing over its translates by `2πN`,
`N` an integer vector of sum zero. The scalar product of two periodic states is a sum over one
such `N` of an integral over the real vectors of sum zero (`LGT.CompactQED.scalarProduct`). The
derivative with respect to `γ_k^R`, with `γ_k = γ_{-k}` one variable, multiplies the Gaussian by
`-(m_k/2π)|x_k|²` (`LGT.CompactQED.hasDerivAt_gaussian`). The Gram matrix of these vectors,
projected onto the orthogonal complement of the state, is computed for all positive even `γ^R`,
even `γ^I` and real `ε` (`LGT.CompactQED.gram_eq`): with `r_k = γ_k^I / γ_k^R`,

`G_{kk'} = (π²/4) m_k m_{k'} (⟨|N_k|²|N_{k'}|²⟩ - ⟨|N_k|²⟩⟨|N_{k'}|²⟩)
  [(1 - r_k²)(1 - r_{k'}²) + 4 r_k r_{k'} + 2i r_k (1 - r_{k'}²) - 2i (1 - r_k²) r_{k'}]
  + δ_{kk'} (…)`.

**Local fix (sign):** the source has `- 4 r_k r_{k'}`. The diagonal term `δ_{kk'} (…)` is the
printed one. Without static charges the printed formula is false at `k = k'` whenever `γ_k^I ≠ 0`
(`LGT.CompactQED.gram_ne_printed`). See `docs/paper-gaps/bezc20_gram_matrix_sign.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 180–222 (the
states), 489–497 (the projection) and 898–907 (the Gram matrix).
-/

open Complex MeasureTheory Finset
open scoped Real ComplexConjugate

noncomputable section

open ManyBody.GaussianSum (ZeroSum)

namespace LGT

namespace CompactQED

open SquareTorus ConstrainedTheta GaussianOverlap

variable {L : ℕ} [NeZero L]

/-- The momenta other than zero. -/
abbrev Momentum (L : ℕ) [NeZero L] : Type :=
  {k : ZMod L × ZMod L // k ≠ 0}

/-- The opposite momentum. -/
def Momentum.neg (k : Momentum L) : Momentum L :=
  ⟨-(k : ZMod L × ZMod L), neg_ne_zero.mpr k.property⟩

/-- The number `m_k` of momenta in the class `{k, -k}`. Source: arXiv:2006.10038v2, lines 198–205
and 872. -/
def mult (k : ZMod L × ZMod L) : ℝ :=
  if k = -k then 1 else 2

/-! ### The states -/

/-- **The complex Gaussian state** `e^{-½ Σ x A x - i Σ ε x}` in the Fourier modes,
`½ Σ x A x = (1/2π) Σ_k |x_k|² (γ_k^R + i γ_k^I)`, on the vectors of sum zero. Source:
arXiv:2006.10038v2, lines 180–195. -/
def gaussian (g h ε : ZMod L × ZMod L → ℝ) (x : ZMod L × ZMod L → ℝ) : ℂ :=
  cexp (-(1 / (2 * π)) * ∑ k ∈ univ.erase 0, (g k + I * h k) *
    ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) - I * ∑ p, ε p * x p)

/-- The derivative of the Gaussian state with respect to `γ_k^R`, where the parameters at `k` and
`-k` are the same variable. Source: arXiv:2006.10038v2, line 489. -/
def tangent (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) (x : ZMod L × ZMod L → ℝ) : ℂ :=
  -(mult k / (2 * π)) * ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) * gaussian g h ε
      x

/-- The vector of sum zero with the coordinates `t` in the basis of the real Fourier modes. -/
def ofCoords (t : Momentum L → ℝ) (p : ZMod L × ZMod L) : ℝ :=
  ∑ k : Momentum L, t k * hartley (k : ZMod L × ZMod L) p

/-- **The scalar product of two periodic states**: the sum over the integer vectors `N` of sum zero
of `∫ conj f(x - 2πN) h(x) dx` over the vectors `x` of sum zero. Source: arXiv:2006.10038v2,
`formal_expectation_value`, lines 212–222. -/
def scalarProduct (f h : (ZMod L × ZMod L → ℝ) → ℂ) : ℂ :=
  ∑' N : ZeroSum (ZMod L × ZMod L), ∫ t : Momentum L → ℝ,
    conj (f fun p ↦ ofCoords t p - 2 * π * (N : ZMod L × ZMod L → ℤ) p) * h (ofCoords t)

/-- **The Gram matrix** `⟨ℙ ∂_k Ψ | ℙ ∂_k' Ψ⟩` of the normalized state, with the projection `ℙ`
onto the orthogonal complement of `Ψ`. Source: arXiv:2006.10038v2, lines 489–497. -/
def gram (g h ε : ZMod L × ZMod L → ℝ) (k k' : ZMod L × ZMod L) : ℂ :=
  scalarProduct (tangent g h ε k) (tangent g h ε k') /
      scalarProduct (gaussian g h ε) (gaussian g h ε) -
    scalarProduct (tangent g h ε k) (gaussian g h ε) /
        scalarProduct (gaussian g h ε) (gaussian g h ε) *
      (scalarProduct (gaussian g h ε) (tangent g h ε k') /
        scalarProduct (gaussian g h ε) (gaussian g h ε))

/-- `tangent` is the derivative in the common parameter of `k` and `-k`. -/
theorem hasDerivAt_gaussian (g h ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L} (hk : k ≠ 0)
    (x : ZMod L × ZMod L → ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussian (fun l ↦ g l + if l = k ∨ l = -k then s else 0) h ε x)
      (tangent g h ε k x) 0 := by
  have hn : ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) (-k)‖ = ‖SquareTorus.fourier (fun p ↦ (x p :
      ℂ)) k‖ := by
    rw [← conj_mode, norm_conj]
  have h1 : ∑ l ∈ univ.erase 0, (if l = k ∨ l = -k then ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) l‖
      ^ 2 else 0) =
      mult k * ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 := by
    rw [← sum_filter]
    by_cases hkk : k = -k
    · have : (univ.erase (0 : ZMod L × ZMod L)).filter (fun l ↦ l = k ∨ l = -k) = {k} := by
        ext l
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_singleton, ← hkk, or_self]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
      rw [this, sum_singleton, mult, ite_eq_left hkk, one_mul]
    · have : (univ.erase (0 : ZMod L × ZMod L)).filter (fun l ↦ l = k ∨ l = -k) = {k, -k} := by
        ext l
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rcases h with rfl | rfl
        · exact hk
        · exact neg_ne_zero.mpr hk
      rw [this, sum_pair hkk, hn, mult, ite_eq_right hkk]
      ring
  have h2 : ∀ s : ℝ, gaussian (fun l ↦ g l + if l = k ∨ l = -k then s else 0) h ε x =
      cexp (s * (-(mult k / (2 * π)) * ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)))
          *
        gaussian g h ε x := fun s ↦ by
    rw [gaussian, gaussian, ← Complex.exp_add]
    congr 1
    have h3 : ∑ l ∈ univ.erase 0, (((g l + if l = k ∨ l = -k then s else 0 : ℝ) : ℂ) + I * h l) *
        ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) l‖ ^ 2 : ℝ) : ℂ) =
        ∑ l ∈ univ.erase 0, (g l + I * h l) * ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) l‖ ^ 2 : ℝ)
            : ℂ) +
          s * ((mult k * ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h1, ofReal_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> push_cast <;> ring
    rw [h3]
    push_cast
    ring
  simp only [h2]
  have h4 := ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (-(mult k / (2 * π) : ℂ) *
    ((‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ))).cexp.mul_const (gaussian g h ε x)
  refine h4.congr_deriv ?_
  simp [tangent]

/-! ### The overlaps in coordinates -/

/-- The component of an integer vector along a real mode. -/
def coord (N : ZMod L × ZMod L → ℤ) (k : Momentum L) : ℝ :=
  ∑ p, hartley (k : ZMod L × ZMod L) p * N p

theorem sum_hartley_mul_ofCoords (t : Momentum L → ℝ) (k : Momentum L) :
    ∑ p, hartley (k : ZMod L × ZMod L) p * ofCoords t p = t k := by
  simp only [ofCoords, mul_sum]
  rw [sum_comm]
  have h : ∀ l : Momentum L, ∑ p, hartley (k : ZMod L × ZMod L) p *
      (t l * hartley (l : ZMod L × ZMod L) p) = if k = l then t l else 0 := fun l ↦ by
    have h1 := isFrame_hartley.orthonormal k l
    calc _ = t l * ∑ p, hartley (k : ZMod L × ZMod L) p * hartley (l : ZMod L × ZMod L) p := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ ↦ by ring
      _ = _ := by rw [h1]; split_ifs <;> simp
  simp [h]

/-- `|x_k|²` for a real vector in terms of the real modes. -/
theorem norm_mode_sq (x : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 =
      ((∑ p, hartley k p * x p) ^ 2 + (∑ p, hartley (-k) p * x p) ^ 2) / 2 := by
  have h1 := mode_mul_mode_neg_ofReal x k
  rw [mode_mul_mode_neg_self] at h1
  have h2 : ∀ l : ZMod L × ZMod L, dot (hartley l) (fun p ↦ (x p : ℂ)) =
      ((∑ p, hartley l p * x p : ℝ) : ℂ) := fun l ↦ by simp [dot]
  rw [h2, h2] at h1
  exact_mod_cast h1.symm

theorem norm_mode_sq_ofCoords (t : Momentum L → ℝ) (k : Momentum L) :
    ‖SquareTorus.fourier (fun p ↦ (ofCoords t p : ℂ)) k‖ ^ 2 = (t k ^ 2 + t k.neg ^ 2) / 2 := by
  rw [norm_mode_sq, sum_hartley_mul_ofCoords]
  have := sum_hartley_mul_ofCoords t k.neg
  simp only [Momentum.neg] at this ⊢
  rw [this]

theorem norm_mode_sq_ofCoords_sub (t : Momentum L → ℝ) (N : ZMod L × ZMod L → ℤ) (k : Momentum L) :
    ‖SquareTorus.fourier (fun p ↦ ((ofCoords t p - 2 * π * N p : ℝ) : ℂ)) k‖ ^ 2 =
      ((t k - 2 * π * coord N k) ^ 2 + (t k.neg - 2 * π * coord N k.neg) ^ 2) / 2 := by
  have h : ∀ l : Momentum L, ∑ p, hartley (l : ZMod L × ZMod L) p *
      (ofCoords t p - 2 * π * N p) = t l - 2 * π * coord N l := fun l ↦ by
    simp only [mul_sub, sum_sub_distrib, sum_hartley_mul_ofCoords, coord, mul_sum]
    congr 1
    exact sum_congr rfl fun p _ ↦ by ring
  rw [norm_mode_sq, h]
  have := h k.neg
  simp only [Momentum.neg] at this ⊢
  rw [this]

theorem norm_mode_sq_intCast (N : ZMod L × ZMod L → ℤ) (k : Momentum L) :
    ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 = (coord N k ^ 2 + coord N k.neg ^ 2) / 2 := by
  have := norm_mode_sq (fun p ↦ (N p : ℝ)) k
  simpa [coord, Momentum.neg] using this

/-- A sum over the momenta with an even coefficient. -/
theorem sum_even {c : ZMod L × ZMod L → ℂ} (hc : ∀ k, c (-k) = c k) (f : Momentum L → ℂ) :
    ∑ k : Momentum L, c k * ((f k + f k.neg) / 2) = ∑ k : Momentum L, c k * f k := by
  have h : ∑ k : Momentum L, c k * f k.neg = ∑ k : Momentum L, c k * f k := by
    let e : Momentum L ≃ Momentum L := ⟨Momentum.neg, Momentum.neg,
      fun k ↦ Subtype.ext (neg_neg _), fun k ↦ Subtype.ext (neg_neg _)⟩
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    simp [e, Momentum.neg, hc]
  simp only [mul_div_assoc', mul_add, ← sum_div, sum_add_distrib, h]
  ring

variable {g h : ZMod L × ZMod L → ℝ}

theorem gaussian_ofCoords (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
    (ε : ZMod L × ZMod L → ℝ) (t : Momentum L → ℝ) :
    gaussian g h ε (ofCoords t) = cexp (-(1 / (2 * π)) * ∑ k : Momentum L, (g k + I * h k) *
      (t k : ℂ) ^ 2 - I * ∑ p, ε p * ofCoords t p) := by
  rw [gaussian, ← sum_modes fun k ↦ ((g k : ℂ) + I * h k) *
    ((‖SquareTorus.fourier (fun p ↦ (ofCoords t p : ℂ)) k‖ ^ 2 : ℝ) : ℂ),
    ← sum_even (c := fun k ↦ (g k : ℂ) + I * h k) (fun k ↦ by rw [hg, hh]) fun k ↦ (t k : ℂ) ^ 2]
  simp only [norm_mode_sq_ofCoords]
  push_cast
  rfl

/-- The product of the state and its translate. -/
theorem conj_gaussian_mul_gaussian (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
    (ε : ZMod L × ZMod L → ℝ) (t : Momentum L → ℝ) (N : ZMod L × ZMod L → ℤ) :
    conj (gaussian g h ε fun p ↦ ofCoords t p - 2 * π * N p) * gaussian g h ε (ofCoords t) =
      cexp (2 * π * I * ∑ p, ((-ε) p) * N p) *
        ∏ k : Momentum L, kernel (g k) (h k) (coord N k) (t k) := by
  have h1 : gaussian g h ε (fun p ↦ ofCoords t p - 2 * π * N p) =
      cexp (-(1 / (2 * π)) * ∑ k : Momentum L, (g k + I * h k) *
        ((t k : ℂ) - 2 * π * coord N k) ^ 2 -
          I * ((∑ p, ε p * (ofCoords t p - 2 * π * N p) : ℝ) : ℂ)) := by
    rw [gaussian, ← sum_modes fun k ↦ ((g k : ℂ) + I * h k) *
      ((‖SquareTorus.fourier (fun p ↦ ((ofCoords t p - 2 * π * N p : ℝ) : ℂ)) k‖ ^ 2 : ℝ) : ℂ),
      ← sum_even (c := fun k ↦ (g k : ℂ) + I * h k) (fun k ↦ by rw [hg, hh])
        fun k ↦ ((t k : ℂ) - 2 * π * coord N k) ^ 2]
    simp only [norm_mode_sq_ofCoords_sub]
    push_cast
    rfl
  rw [h1, gaussian_ofCoords hg hh, ← exp_conj]
  simp only [kernel, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have h2 : ∀ R : ℝ, conj (-(1 / (2 * π)) * ∑ k : Momentum L, (g k + I * h k) *
      ((t k : ℂ) - 2 * π * coord N k) ^ 2 - I * (R : ℂ)) =
      ∑ k : Momentum L, -((g k - I * h k) / (2 * π)) * ((t k : ℂ) - 2 * π * coord N k) ^ 2 +
        I * R := fun R ↦ by
    rw [map_sub, map_mul, map_sum, mul_sum]
    simp only [map_neg, map_mul, map_div₀, map_one, map_add, map_sub, map_pow, conj_ofReal, conj_I,
      map_ofNat]
    rw [neg_mul, sub_neg_eq_add]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  have h3 : ∑ p, ε p * (ofCoords t p - 2 * π * N p) =
      ∑ p, ε p * ofCoords t p + 2 * π * ∑ p, (-ε) p * N p := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by rw [Pi.neg_apply]; ring
  have h4 : -(1 / (2 * π)) * ∑ k : Momentum L, (g k + I * h k) * (t k : ℂ) ^ 2 =
      -∑ k : Momentum L, (g k + I * h k) / (2 * π) * (t k : ℂ) ^ 2 := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h2, h3, h4, sum_sub_distrib]
  push_cast
  ring

/-- The parameters `γ_k = γ_k^R + (γ_k^I)² / γ_k^R`. Source: arXiv:2006.10038v2, line 233. -/
def total (g h : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℝ :=
  g k + h k ^ 2 / g k

theorem prod_overlap (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
    (ε : ZMod L × ZMod L → ℝ) (N : ZMod L × ZMod L → ℤ) :
    cexp (2 * π * I * ((∑ p, ε p * N p : ℝ) : ℂ)) *
      ∏ k : Momentum L, (overlap (g k) (h k) (coord N k) : ℂ) =
      (∏ k : Momentum L, (√(π ^ 2 / g k) : ℂ)) * weight (total g h) ε N := by
  have hd : ∀ k : Momentum L, dot (hartley (k : ZMod L × ZMod L)) (fun p ↦ (N p : ℂ)) =
      coord N k := fun k ↦ dot_intCast _ _
  rw [← high_ofReal (fun k ↦ by simp only [total, hg, hh]), high]
  simp only [frame, coeff, hd, overlap, ofReal_mul, prod_mul_distrib]
  rw [mul_left_comm]
  congr 1
  simp only [ofReal_exp]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [sub_eq_add_neg, mul_sum _ _ (π : ℂ), ← sum_neg_distrib]
  push_cast
  congr 1
  exact sum_congr rfl fun k _ ↦ by rw [total]; push_cast; ring

/-- The expectation of `|x_k|²` in the bra variable. -/
def braMode (g h : ZMod L × ZMod L → ℝ) (k : Momentum L) (N : ZMod L × ZMod L → ℤ) : ℂ :=
  π / (2 * g k) + π ^ 2 * (1 + I * (h k / g k)) ^ 2 * ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖
      ^ 2 : ℝ) : ℂ)

/-- The expectation of `|x_k|²` in the ket variable. -/
def ketMode (g h : ZMod L × ZMod L → ℝ) (k : Momentum L) (N : ZMod L × ZMod L → ℤ) : ℂ :=
  π / (2 * g k) + π ^ 2 * (1 - I * (h k / g k)) ^ 2 * ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖
      ^ 2 : ℝ) : ℂ)

/-- The correlation of the two modes for one momentum. -/
def corrMode (g h : ZMod L × ZMod L → ℝ) (k : Momentum L) (N : ZMod L × ZMod L → ℤ) : ℂ :=
  1 / mult (k : ZMod L × ZMod L) * (2 * (π / (2 * g k)) ^ 2 - 4 * (π / (2 * g k)) * π ^ 2 *
    (1 + (h k / g k) ^ 2) * ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ))

/-- The normalization of the Gaussian integrals. -/
def prefactor (g : ZMod L × ZMod L → ℝ) : ℂ :=
  ∏ k : Momentum L, (√(π ^ 2 / g k) : ℂ)

theorem prefactor_ne_zero (h0 : ∀ k ≠ 0, 0 < g k) : prefactor g ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k _ ↦ ofReal_ne_zero.mpr ?_
  have := h0 k k.property
  have := Real.pi_pos
  positivity

theorem sum_pair_corr (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (k k' : Momentum L)
    (N : ZMod L × ZMod L → ℤ) :
    ((if k = k' then corr (g k) (h k) (coord N k) else 0) +
      (if k = k'.neg then corr (g k) (h k) (coord N k) else 0) +
      (if k.neg = k' then corr (g k.neg) (h k.neg) (coord N k.neg) else 0) +
      (if k.neg = k'.neg then corr (g k.neg) (h k.neg) (coord N k.neg) else 0)) / 4 =
      if k' = k ∨ k' = k.neg then corrMode g h k N else 0 := by
  have hnn : ∀ l : Momentum L, l.neg.neg = l := fun l ↦ Subtype.ext (neg_neg _)
  have hc : corr (g k.neg) (h k.neg) (coord N k.neg) = corr (g k) (h k) (coord N k.neg) := by
    simp only [Momentum.neg, hg, hh]
  have h3 : ∀ l : Momentum L, k = l.neg ↔ l = k.neg := fun l ↦
    ⟨fun e ↦ by rw [e, hnn], fun e ↦ by rw [e, hnn]⟩
  have h4 : ∀ l : Momentum L, k.neg = l.neg ↔ l = k := fun l ↦
    ⟨fun e ↦ by rw [← hnn l, ← e, hnn], fun e ↦ by rw [e]⟩
  simp only [hc, h3, h4, @eq_comm _ k k', @eq_comm _ k.neg k']
  rw [corrMode, norm_mode_sq_intCast]
  by_cases hk : k.neg = k
  · have hm : mult (k : ZMod L × ZMod L) = 1 := ite_eq_left (congrArg Subtype.val hk).symm
    rw [hk, hm]
    by_cases h5 : k' = k
    · simp only [h5, or_self, ite_true, corr]
      push_cast
      ring
    · simp [h5]
  · have hm : mult (k : ZMod L × ZMod L) = 2 :=
      ite_eq_right fun e ↦ hk (Subtype.ext e.symm)
    rw [hm]
    by_cases h5 : k' = k
    · subst h5
      simp only [Ne.symm hk, true_or, ite_true, ite_false, corr]
      push_cast
      ring
    · by_cases h6 : k' = k.neg
      · simp only [h6, hk, or_true, ite_true, ite_false, corr]
        push_cast
        ring
      · simp [h5, h6]

/-- The four integrals of one translate `N`. -/
theorem integral_tangent (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
    (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ) (k k' : Momentum L)
    (N : ZMod L × ZMod L → ℤ) :
    ∫ t : Momentum L → ℝ, conj (gaussian g h ε fun p ↦ ofCoords t p - 2 * π * N p) *
        gaussian g h ε (ofCoords t) = prefactor g * weight (total g h) (-ε) N ∧
    ∫ t : Momentum L → ℝ, conj (tangent g h ε k fun p ↦ ofCoords t p - 2 * π * N p) *
        gaussian g h ε (ofCoords t) =
      -(mult (k : ZMod L × ZMod L) / (2 * π)) * prefactor g *
        (weight (total g h) (-ε) N * braMode g h k N) ∧
    ∫ t : Momentum L → ℝ, conj (gaussian g h ε fun p ↦ ofCoords t p - 2 * π * N p) *
        tangent g h ε k' (ofCoords t) =
      -(mult (k' : ZMod L × ZMod L) / (2 * π)) * prefactor g *
        (weight (total g h) (-ε) N * ketMode g h k' N) ∧
    ∫ t : Momentum L → ℝ, conj (tangent g h ε k fun p ↦ ofCoords t p - 2 * π * N p) *
        tangent g h ε k' (ofCoords t) =
      mult (k : ZMod L × ZMod L) * mult (k' : ZMod L × ZMod L) / (2 * π) ^ 2 * prefactor g *
        (weight (total g h) (-ε) N * (braMode g h k N * ketMode g h k' N +
          if k' = k ∨ k' = k.neg then corrMode g h k N else 0)) := by
  have hp : ∀ k : Momentum L, 0 < g k := fun k ↦ h0 k k.property
  obtain ⟨i1, i2, i3, i4⟩ := integral_prod_kernel hp (fun k ↦ h k) (coord N)
  set K : (Momentum L → ℝ) → ℂ := fun t ↦
    ∏ k : Momentum L, kernel (g k) (h k) (coord N k) (t k) with hK
  set u : ℂ := cexp (2 * π * I * ((∑ p, (-ε) p * N p : ℝ) : ℂ))
  set O : ℂ := ∏ k : Momentum L, (overlap (g k) (h k) (coord N k) : ℂ)
  have hO : u * O = prefactor g * weight (total g h) (-ε) N := prod_overlap hg hh (-ε) N
  have hG : ∀ t, conj (gaussian g h ε fun p ↦ ofCoords t p - 2 * π * N p) *
      gaussian g h ε (ofCoords t) = u * K t := fun t ↦ conj_gaussian_mul_gaussian hg hh ε t N
  -- the quadratic factors
  let B : Momentum L → (Momentum L → ℝ) → ℂ := fun k t ↦ ((t k : ℂ) - 2 * π * coord N k) ^ 2
  let C : Momentum L → (Momentum L → ℝ) → ℂ := fun k t ↦ (t k : ℂ) ^ 2
  have hB : ∀ t, conj (tangent g h ε k fun p ↦ ofCoords t p - 2 * π * N p) =
      -(mult (k : ZMod L × ZMod L) / (2 * π)) * ((B k t + B k.neg t) / 2) *
        conj (gaussian g h ε fun p ↦ ofCoords t p - 2 * π * N p) := fun t ↦ by
    rw [tangent, norm_mode_sq_ofCoords_sub]
    simp only [map_mul, map_neg, map_div₀, conj_ofReal, map_ofNat, B]
    push_cast
    ring
  have hC : ∀ t, tangent g h ε k' (ofCoords t) =
      -(mult (k' : ZMod L × ZMod L) / (2 * π)) * ((C k' t + C k'.neg t) / 2) *
        gaussian g h ε (ofCoords t) := fun t ↦ by
    rw [tangent, norm_mode_sq_ofCoords]
    push_cast
    ring
  have jB : ∀ i, Integrable fun t ↦ K t * B i t := fun i ↦ by
    simpa using integrable_prod_kernel hp (fun k ↦ h k) (coord N) {i} ∅
  have jC : ∀ j, Integrable fun t ↦ K t * C j t := fun j ↦ by
    simpa using integrable_prod_kernel hp (fun k ↦ h k) (coord N) ∅ {j}
  have jBC : ∀ i j, Integrable fun t ↦ K t * (B i t * C j t) := fun i j ↦ by
    simpa using integrable_prod_kernel hp (fun k ↦ h k) (coord N) {i} {j}
  have hbra : (braSq (g k) (h k) (coord N k) + braSq (g k.neg) (h k.neg) (coord N k.neg)) / 2 =
      braMode g h k N := by
    rw [braMode, norm_mode_sq_intCast, braSq, braSq]
    simp only [Momentum.neg, hg, hh]
    push_cast
    ring
  have hket :
      (ketSq (g k') (h k') (coord N k') + ketSq (g k'.neg) (h k'.neg) (coord N k'.neg)) / 2 =
      ketMode g h k' N := by
    rw [ketMode, norm_mode_sq_intCast, ketSq, ketSq]
    simp only [Momentum.neg, hg, hh]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hG]
    rw [integral_const_mul, i1, hO]
  · have h1 : ∀ t, conj (tangent g h ε k fun p ↦ ofCoords t p - 2 * π * N p) *
        gaussian g h ε (ofCoords t) = -(mult (k : ZMod L × ZMod L) / (2 * π)) / 2 * u *
          (K t * B k t + K t * B k.neg t) := fun t ↦ by
      rw [hB, mul_assoc, hG]
      ring
    simp only [h1]
    rw [integral_const_mul, integral_add (jB _) (jB _), i3, i3, mul_assoc (_ : ℂ) (prefactor g),
      ← mul_assoc (prefactor g), ← hO, ← hbra]
    ring
  · have h1 : ∀ t, conj (gaussian g h ε fun p ↦ ofCoords t p - 2 * π * N p) *
        tangent g h ε k' (ofCoords t) = -(mult (k' : ZMod L × ZMod L) / (2 * π)) / 2 * u *
          (K t * C k' t + K t * C k'.neg t) := fun t ↦ by
      rw [hC, mul_left_comm, hG]
      ring
    simp only [h1]
    rw [integral_const_mul, integral_add (jC _) (jC _), i2, i2, mul_assoc (_ : ℂ) (prefactor g),
      ← mul_assoc (prefactor g), ← hO, ← hket]
    ring
  · have h1 : ∀ t, conj (tangent g h ε k fun p ↦ ofCoords t p - 2 * π * N p) *
        tangent g h ε k' (ofCoords t) = mult (k : ZMod L × ZMod L) * mult (k' : ZMod L × ZMod L) /
          (2 * π) ^ 2 / 4 * u * ((K t * (B k t * C k' t) + K t * (B k t * C k'.neg t)) +
            (K t * (B k.neg t * C k' t) + K t * (B k.neg t * C k'.neg t))) := fun t ↦ by
      rw [hC, hB, mul_mul_mul_comm, hG]
      ring
    simp only [h1]
    rw [integral_const_mul]
    have j1 := integral_add ((jBC k k').add (jBC k k'.neg)) ((jBC k.neg k').add (jBC k.neg k'.neg))
    simp only [Pi.add_apply] at j1
    rw [j1, integral_add (jBC _ _) (jBC _ _), integral_add (jBC _ _) (jBC _ _), i4, i4, i4, i4,
      mul_assoc (_ : ℂ) (prefactor g), ← mul_assoc (prefactor g), ← hO, ← hket, ← hbra,
      ← sum_pair_corr hg hh k k' N]
    ring

/-! ### The averages -/

/-- The average of an even function does not depend on the sign of `ε`. -/
theorem electricMean_neg (γ ε : ZMod L × ZMod L → ℝ) {f : (ZMod L × ZMod L → ℤ) → ℂ}
    (hf : ∀ N, f (-N) = f N) : electricMean γ (-ε) f = electricMean γ ε f := by
  let e : ZeroSum (ZMod L × ZMod L) ≃ ZeroSum (ZMod L × ZMod L) :=
    (Equiv.neg _).subtypeEquiv fun N ↦ by simp
  have hw : ∀ N : ZMod L × ZMod L → ℤ, weight γ (-ε) (-N) = weight γ ε N := fun N ↦ by
    have h1 : ∀ k, SquareTorus.fourier (fun p ↦ (((-N) p : ℤ) : ℂ)) k = -SquareTorus.fourier (fun p
        ↦ (N p : ℂ)) k := fun k ↦ by
      simp [SquareTorus.fourier]
    simp only [weight, h1, norm_neg]
    congr 4
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul_neg]
  have h2 : ∀ F : (ZMod L × ZMod L → ℤ) → ℂ, ∑' N : ZeroSum (ZMod L × ZMod L), F (-N.val) =
      ∑' N : ZeroSum (ZMod L × ZMod L), F N := fun F ↦ e.tsum_eq fun N ↦ F N
  have h3 := h2 fun N ↦ weight γ (-ε) N * f N
  have h4 := h2 fun N ↦ weight γ (-ε) N
  simp only [hw, hf] at h3 h4
  rw [electricMean, electricMean, ← h3, ← h4]

theorem mode_neg_intCast (N : ZMod L × ZMod L → ℤ) (k : ZMod L × ZMod L) :
    ‖SquareTorus.fourier (fun p ↦ (((-N) p : ℤ) : ℂ)) k‖ = ‖SquareTorus.fourier (fun p ↦ (N p : ℂ))
        k‖ := by
  rw [← norm_neg]
  simp [SquareTorus.fourier]

/-- The modes are bounded by the square length. -/
theorem norm_mode_sq_le (x : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 ≤ ∑ p, x p ^ 2 := by
  have h1 : ∀ l : Momentum L, (∑ p, hartley (l : ZMod L × ZMod L) p * x p) ^ 2 ≤ ∑ p, x p ^ 2 :=
    fun l ↦ by
      refine (single_le_sum (f := fun l : Momentum L ↦
        (∑ p, hartley (l : ZMod L × ZMod L) p * x p) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (mem_univ l)).trans ?_
      rw [isFrame_hartley.sum_sq]
      exact sub_le_self _ (by positivity)
  have h2 := h1 k
  have h3 := h1 k.neg
  simp only [Momentum.neg] at h3
  rw [norm_mode_sq]
  linarith

/-- The averages of the products `|N_k|² |N_k'|²` converge. -/
theorem summable_weight_mul_mul {γ : ZMod L × ZMod L → ℝ} (hγ : ∀ k, γ (-k) = γ k)
    (h0 : ∀ k ≠ 0, 0 < γ k) (ε : ZMod L × ZMod L → ℝ) (k k' : Momentum L) :
    Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ weight γ ε N *
      (((‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) *
        ((‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) k'‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_forall_le (γ := coeff γ) fun k ↦ h0 _ k.property
  have hπ := Real.pi_pos
  set R := ∑ p, ‖(ε p : ℂ)‖
  have hR : ∀ p, ‖(ε p : ℂ)‖ ≤ R := fun p ↦
    single_le_sum (f := fun p ↦ ‖(ε p : ℂ)‖) (fun _ _ ↦ norm_nonneg _) (mem_univ p)
  have ha : 0 < π * c / 2 := by positivity
  refine .of_norm_bounded (((summable_majorant (P := ZMod L × ZMod L) ha (2 * π * R)).subtype
    fun N : ZMod L × ZMod L → ℤ ↦ ∑ p, N p = 0).mul_left (2 / (π * c / 2) ^ 2)) fun N ↦ ?_
  set s : ℝ := ∑ p, ((N : ZMod L × ZMod L → ℤ) p : ℝ) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := norm_high_le isFrame_hartley hc hR N.property
  have h2 : ∀ l : Momentum L, ‖SquareTorus.fourier (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℂ)) l‖ ^
      2 ≤ s :=
    fun l ↦ by simpa using norm_mode_sq_le (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℝ)) l
  have h3 : s ^ 2 ≤ 2 / (π * c / 2) ^ 2 * Real.exp (π * c / 2 * s) := by
    have h4 := Real.pow_div_factorial_le_exp (π * c / 2 * s) (by positivity) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simp only [Nat.factorial_two, Nat.cast_ofNat, mul_pow] at h4
    rw [div_le_iff₀ (by norm_num)] at h4
    linarith
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← high_ofReal hγ]
  calc _ ≤ Real.exp (∑ p, (-(π * c) * ((N : ZMod L × ZMod L → ℤ) p : ℝ) ^ 2 +
          2 * π * R * |((N : ZMod L × ZMod L → ℤ) p : ℝ)|)) *
          (2 / (π * c / 2) ^ 2 * Real.exp (π * c / 2 * s)) := by
        refine mul_le_mul h1 (le_trans ?_ h3) (by positivity) (Real.exp_pos _).le
        rw [sq s]
        exact mul_le_mul (h2 k) (h2 k') (by positivity) hs0
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, Function.comp_apply]
        congr 2
        simp only [sum_add_distrib, ← mul_sum, ← hs]
        ring

/-- The average `⟨|N_k|²⟩`. -/
def meanSq (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  electricMean (total g h) ε fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)

/-- The average `⟨|N_k|² |N_k'|²⟩`. -/
def meanSqMul (g h ε : ZMod L × ZMod L → ℝ) (k k' : ZMod L × ZMod L) : ℂ :=
  electricMean (total g h) ε fun N ↦ ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 : ℝ) : ℂ) *
    ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k'‖ ^ 2 : ℝ) : ℂ)

/-- The term of the Gram matrix for `k' = ± k`,
`m_k (1 / (8 (γ_k^R)²) - (π/2) ⟨|N_k|²⟩ (1/γ_k^R + (γ_k^I)² / (γ_k^R)³))`. Source:
arXiv:2006.10038v2, line 904. -/
def gramDiag (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  mult k * (1 / (8 * g k ^ 2) - π / 2 * meanSq g h ε k * (1 / g k + h k ^ 2 / g k ^ 3))

/-- The variances and the correlations of the fluctuations combine to the Gram matrix. -/
private theorem gram_algebra {S c m m' p V V' A A' u u' w D d : ℂ} (hS : S ≠ 0) (hc : c ≠ 0)
    (hm : m ≠ 0) (hp : p ≠ 0) :
    m * m' / p ^ 2 * c * ((V * V' + d / m * (2 * V ^ 2)) * S + (A * V' - d / m * D) * (u * S) +
      V * A' * (u' * S) + A * A' * (w * S)) / (c * S) -
      -(m / p) * c * (V * S + A * (u * S)) / (c * S) *
        (-(m' / p) * c * (V' * S + A' * (u' * S)) / (c * S)) =
      m * m' / p ^ 2 * (A * A' * (w - u * u')) + d * m' / p ^ 2 * (2 * V ^ 2 - D * u) := by
  field_simp
  ring

/-- The scalar products of the state and the tangent vectors in terms of the averages. -/
theorem exists_scalarProduct_eq (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k)
    (h0 : ∀ k ≠ 0, 0 < g k) (ε : ZMod L × ZMod L → ℝ) {k k' : ZMod L × ZMod L} (hk : k ≠ 0)
    (hk' : k' ≠ 0) {d : ℂ} (hd : d = if k' = k ∨ k' = -k then 1 else 0) :
    ∃ S : ℂ, S ≠ 0 ∧
    scalarProduct (gaussian g h ε) (gaussian g h ε) = prefactor g * S ∧
    scalarProduct (tangent g h ε k) (gaussian g h ε) =
      -(mult k / (2 * π)) * prefactor g * (π / (2 * g k) * S +
        π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (meanSq g h ε k * S)) ∧
    scalarProduct (gaussian g h ε) (tangent g h ε k') =
      -(mult k' / (2 * π)) * prefactor g * (π / (2 * g k') * S +
        π ^ 2 * (1 - I * (h k' / g k')) ^ 2 * (meanSq g h ε k' * S)) ∧
    scalarProduct (tangent g h ε k) (tangent g h ε k') =
      mult k * mult k' / (2 * π) ^ 2 * prefactor g *
        ((π / (2 * g k) * (π / (2 * g k')) + d / mult k * (2 * (π / (2 * g k)) ^ 2)) * S +
          (π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (π / (2 * g k')) -
            d / mult k * (4 * (π / (2 * g k)) * π ^ 2 * (1 + (h k / g k) ^ 2))) *
            (meanSq g h ε k * S) +
          π / (2 * g k) * (π ^ 2 * (1 - I * (h k' / g k')) ^ 2) * (meanSq g h ε k' * S) +
          π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (π ^ 2 * (1 - I * (h k' / g k')) ^ 2) *
            (meanSqMul g h ε k k' * S)) := by
  have hγ : ∀ k, total g h (-k) = total g h k := fun k ↦ by simp only [total, hg, hh]
  have hγ0 : ∀ k ≠ 0, 0 < total g h k := fun k hk ↦
    add_pos_of_pos_of_nonneg (h0 k hk) (div_nonneg (sq_nonneg _) (h0 k hk).le)
  let q : Momentum L := ⟨k, hk⟩
  let q' : Momentum L := ⟨k', hk'⟩
  let f : ZMod L × ZMod L → (ZMod L × ZMod L → ℤ) → ℂ := fun l N ↦
    ((‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) l‖ ^ 2 : ℝ) : ℂ)
  let W : (ZMod L × ZMod L → ℤ) → ℂ := weight (total g h) (-ε)
  have hW : ∑' N : ZeroSum (ZMod L × ZMod L), W N ≠ 0 := by
    obtain ⟨c, hc, h1⟩ := exists_sums hγ hγ0
    have h2 := (h1 fun p ↦ ((-ε) p : ℂ)).1
    simp only [high_ofReal hγ, low_ofReal hγ, ← ofReal_tsum] at h2
    rw [h2]
    exact mul_ne_zero (ofReal_ne_zero.mpr hc.ne')
      (ofReal_ne_zero.mpr (tsum_dualWeight_pos hγ hγ0 _).ne')
  have s0 : Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ W N := by
    have := summable_high (isFrame_hartley (L := L)) (γ := coeff (total g h))
      (fun k ↦ hγ0 _ k.property) fun p ↦ ((-ε) p : ℂ)
    simpa only [high_ofReal hγ] using this
  have s1 : ∀ l ≠ 0, Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ W N * f l N := fun l hl ↦ by
    obtain ⟨c, hc, h1⟩ := exists_sums hγ hγ0
    have h2 := ((h1 fun p ↦ ((-ε) p : ℂ)).2.1 l hl).2.1
    refine h2.congr fun N ↦ ?_
    have h3 := mode_mul_mode_neg_ofReal (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℝ)) l
    simp only [ofReal_intCast] at h3
    rw [h3, high_ofReal hγ]
  have s2 : Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ W N * (f k N * f k' N) :=
    summable_weight_mul_mul hγ hγ0 (-ε) q q'
  -- the averages
  have m1 : ∀ l, meanSq g h ε l = (∑' N : ZeroSum (ZMod L × ZMod L), W N * f l N) /
      ∑' N : ZeroSum (ZMod L × ZMod L), W N := fun l ↦ by
    rw [meanSq, ← electricMean_neg _ _ fun N ↦ by rw [mode_neg_intCast]]
    rfl
  have m2 : meanSqMul g h ε k k' = (∑' N : ZeroSum (ZMod L × ZMod L), W N * (f k N * f k' N)) /
      ∑' N : ZeroSum (ZMod L × ZMod L), W N := by
    rw [meanSqMul, ← electricMean_neg _ _ fun N ↦ by rw [mode_neg_intCast, mode_neg_intCast]]
    rfl
  -- the scalar products
  have hi := fun N ↦ integral_tangent hg hh h0 ε q q' N
  have e0 : scalarProduct (gaussian g h ε) (gaussian g h ε) =
      prefactor g * ∑' N : ZeroSum (ZMod L × ZMod L), W N := by
    rw [scalarProduct, ← tsum_mul_left]
    exact tsum_congr fun N ↦ (hi N).1
  have a1 := s0.hasSum.mul_left (π / (2 * g k) : ℂ)
  have a1' := s0.hasSum.mul_left (π / (2 * g k') : ℂ)
  have e1 : scalarProduct (tangent g h ε k) (gaussian g h ε) =
      -(mult k / (2 * π)) * prefactor g * (π / (2 * g k) * ∑' N : ZeroSum (ZMod L × ZMod L), W N +
        π ^ 2 * (1 + I * (h k / g k)) ^ 2 * ∑' N : ZeroSum (ZMod L × ZMod L), W N * f k N) := by
    have h1 := (s0.hasSum.mul_left (π / (2 * g k) : ℂ)).add
      ((s1 k hk).hasSum.mul_left (π ^ 2 * (1 + I * (h k / g k)) ^ 2))
    rw [scalarProduct, ← h1.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun N ↦ ((hi N).2.1).trans ?_
    simp only [braMode, W, f, q]
    ring
  have e2 : scalarProduct (gaussian g h ε) (tangent g h ε k') =
      -(mult k' / (2 * π)) * prefactor g *
        (π / (2 * g k') * ∑' N : ZeroSum (ZMod L × ZMod L), W N +
        π ^ 2 * (1 - I * (h k' / g k')) ^ 2 *
          ∑' N : ZeroSum (ZMod L × ZMod L), W N * f k' N) := by
    have h1 := (s0.hasSum.mul_left (π / (2 * g k') : ℂ)).add
      ((s1 k' hk').hasSum.mul_left (π ^ 2 * (1 - I * (h k' / g k')) ^ 2))
    rw [scalarProduct, ← h1.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun N ↦ ((hi N).2.2.1).trans ?_
    simp only [ketMode, W, f, q']
    ring
  have e3 : scalarProduct (tangent g h ε k) (tangent g h ε k') =
      mult k * mult k' / (2 * π) ^ 2 * prefactor g *
        ((π / (2 * g k) * (π / (2 * g k')) + d / mult k * (2 * (π / (2 * g k)) ^ 2)) *
            ∑' N : ZeroSum (ZMod L × ZMod L), W N +
          (π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (π / (2 * g k')) -
            d / mult k * (4 * (π / (2 * g k)) * π ^ 2 * (1 + (h k / g k) ^ 2))) *
            ∑' N : ZeroSum (ZMod L × ZMod L), W N * f k N +
          π / (2 * g k) * (π ^ 2 * (1 - I * (h k' / g k')) ^ 2) *
            ∑' N : ZeroSum (ZMod L × ZMod L), W N * f k' N +
          π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (π ^ 2 * (1 - I * (h k' / g k')) ^ 2) *
            ∑' N : ZeroSum (ZMod L × ZMod L), W N * (f k N * f k' N)) := by
    have h1 := (((s0.hasSum.mul_left (π / (2 * g k) * (π / (2 * g k')) +
      d / mult k * (2 * (π / (2 * g k)) ^ 2) : ℂ)).add
      ((s1 k hk).hasSum.mul_left (π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (π / (2 * g k')) -
            d / mult k * (4 * (π / (2 * g k)) * π ^ 2 * (1 + (h k / g k) ^ 2)) : ℂ))).add
      ((s1 k' hk').hasSum.mul_left (π / (2 * g k) * (π ^ 2 * (1 - I * (h k' / g k')) ^ 2) : ℂ))).add
      (s2.hasSum.mul_left
        (π ^ 2 * (1 + I * (h k / g k)) ^ 2 * (π ^ 2 * (1 - I * (h k' / g k')) ^ 2) : ℂ))
    rw [scalarProduct, ← h1.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun N ↦ ((hi N).2.2.2).trans ?_
    have h2 : (if q' = q ∨ q' = q.neg then corrMode g h q N else 0) = d * corrMode g h q N := by
      have h3 : (q' = q ∨ q' = q.neg) ↔ (k' = k ∨ k' = -k) := by
        simp only [q, q', Momentum.neg, Subtype.mk.injEq]
      rw [hd]
      simp only [h3]
      split_ifs <;> simp
    rw [h2]
    simp only [braMode, ketMode, corrMode, W, f, q, q']
    ring
  have n1 := div_mul_cancel₀ (∑' N : ZeroSum (ZMod L × ZMod L), W N * f k N) hW
  have n1' := div_mul_cancel₀ (∑' N : ZeroSum (ZMod L × ZMod L), W N * f k' N) hW
  have n2 := div_mul_cancel₀ (∑' N : ZeroSum (ZMod L × ZMod L), W N * (f k N * f k' N)) hW
  rw [← m1] at n1 n1'
  rw [← m2] at n2
  rw [← n1] at e1 e3
  rw [← n1'] at e2 e3
  rw [← n2] at e3
  exact ⟨_, hW, e0, e1, e2, e3⟩

/-- **The Gram matrix of the tangent vectors**, with `r_k = γ_k^I / γ_k^R`:
`G_{kk'} = (π²/4) m_k m_k' (⟨|N_k|² |N_k'|²⟩ - ⟨|N_k|²⟩ ⟨|N_k'|²⟩)
  [(1 - r²)(1 - r'²) + 4 r r' + 2i r (1 - r'²) - 2i (1 - r²) r'] + δ_{kk'} (…)`,
where `δ` refers to the classes `{k, -k}`.

**Local fix (sign):** arXiv:2006.10038v2, line 903, has `- 4 r r'`; see
`docs/paper-gaps/bezc20_gram_matrix_sign.tex`. -/
theorem gram_eq (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k)
    (ε : ZMod L × ZMod L → ℝ) {k k' : ZMod L × ZMod L} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    gram g h ε k k' = π ^ 2 / 4 * mult k * mult k' *
        (meanSqMul g h ε k k' - meanSq g h ε k * meanSq g h ε k') *
        ((1 - (h k / g k) ^ 2) * (1 - (h k' / g k') ^ 2) + 4 * (h k / g k) * (h k' / g k') +
          2 * I * (h k / g k) * (1 - (h k' / g k') ^ 2) -
          2 * I * (1 - (h k / g k) ^ 2) * (h k' / g k')) +
      if k' = k ∨ k' = -k then gramDiag g h ε k else 0 := by
  set d : ℂ := if k' = k ∨ k' = -k then 1 else 0 with hd
  obtain ⟨S, hW, e0, e1, e2, e3⟩ := exists_scalarProduct_eq hg hh h0 ε hk hk' hd
  have hmk : (if k' = k ∨ k' = -k then gramDiag g h ε k else 0) = d * gramDiag g h ε k := by
    rw [hd]
    split_ifs <;> simp
  have hdm : d * mult k' = d * mult k := by
    rw [hd]
    split_ifs with h5
    · rcases h5 with rfl | rfl
      · rfl
      · simp only [mult, neg_neg, @eq_comm _ (-k) k]
    · simp
  have hc := prefactor_ne_zero h0
  have hgk : (g k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h0 k hk).ne'
  have hm : (mult k : ℂ) ≠ 0 := by rw [mult]; split_ifs <;> simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hmk, gramDiag, gram, e0, e1, e2, e3]
  rw [gram_algebra hW hc hm (by simp [hπ])]
  have e4 : d * (mult k' : ℂ) / (2 * π) ^ 2 * (2 * (π / (2 * g k)) ^ 2 -
      4 * (π / (2 * g k)) * π ^ 2 * (1 + (h k / g k) ^ 2) * meanSq g h ε k) =
      d * (mult k * (1 / (8 * g k ^ 2) - π / 2 * meanSq g h ε k *
        (1 / g k + h k ^ 2 / g k ^ 3))) := by
    rw [hdm]
    field_simp
    ring
  rw [e4]
  congr 1
  generalize (h k / g k : ℂ) = r
  generalize (h k' / g k' : ℂ) = r'
  have h7 : (1 + I * r) ^ 2 * (1 - I * r') ^ 2 = (1 - r ^ 2) * (1 - r' ^ 2) + 4 * r * r' +
      2 * I * r * (1 - r' ^ 2) - 2 * I * (1 - r ^ 2) * r' := by
    have h8 : (1 + I * r) ^ 2 = 1 - r ^ 2 + 2 * I * r := by linear_combination r ^ 2 * I_sq
    have h9 : (1 - I * r') ^ 2 = 1 - r' ^ 2 - 2 * I * r' := by linear_combination r' ^ 2 * I_sq
    rw [h8, h9]
    linear_combination (-4 * r * r') * I_sq
  rw [← h7]
  field_simp
  ring

/-- A nonconstant character takes a value other than one. -/
theorem exists_wave_ne_one {k : ZMod L × ZMod L} (hk : k ≠ 0) : ∃ p, wave k p ≠ 1 := by
  by_contra! h1
  have h2 := sum_wave_right k
  rw [ite_eq_right hk] at h2
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h2
  exact Fintype.card_ne_zero h2

/-- Without static charges `|N_k|²` has a nonzero variance. -/
theorem variance_ne_zero (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k)
    {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    meanSqMul g h 0 k k - meanSq g h 0 k * meanSq g h 0 k ≠ 0 := by
  have hγ : ∀ k, total g h (-k) = total g h k := fun k ↦ by simp only [total, hg, hh]
  have hγ0 : ∀ k ≠ 0, 0 < total g h k := fun k hk ↦
    add_pos_of_pos_of_nonneg (h0 k hk) (div_nonneg (sq_nonneg _) (h0 k hk).le)
  let ρ : (ZMod L × ZMod L → ℤ) → ℝ := fun N ↦
    Real.exp (-π * ∑ k ∈ univ.erase 0, ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2 * total g h
        k)
  let f : (ZMod L × ZMod L → ℤ) → ℝ := fun N ↦ ‖SquareTorus.fourier (fun p ↦ (N p : ℂ)) k‖ ^ 2
  have hρ : ∀ N, 0 < ρ N := fun N ↦ Real.exp_pos _
  have hw : ∀ N, weight (total g h) 0 N = ρ N := fun N ↦ by simp [weight, ρ]
  have s0 : Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ ρ N := by
    have := summable_high (isFrame_hartley (L := L)) (γ := coeff (total g h))
      (fun k ↦ hγ0 _ k.property) fun p ↦ ((0 : ZMod L × ZMod L → ℝ) p : ℂ)
    exact Complex.summable_ofReal.mp (by simpa only [high_ofReal hγ, hw] using this)
  have s1 : Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ ρ N * f N := by
    obtain ⟨c, hc, h1⟩ := exists_sums hγ hγ0
    have h2 := ((h1 fun p ↦ ((0 : ZMod L × ZMod L → ℝ) p : ℂ)).2.1 k hk).2.1
    refine Complex.summable_ofReal.mp (h2.congr fun N ↦ ?_)
    have h3 := mode_mul_mode_neg_ofReal (fun p ↦ ((N : ZMod L × ZMod L → ℤ) p : ℝ)) k
    simp only [ofReal_intCast] at h3
    rw [h3, high_ofReal hγ, hw, ofReal_mul]
  have s2 : Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ ρ N * (f N * f N) := by
    refine Complex.summable_ofReal.mp ((summable_weight_mul_mul hγ hγ0 0 ⟨k, hk⟩ ⟨k, hk⟩).congr
      fun N ↦ ?_)
    rw [hw, ofReal_mul, ofReal_mul]
  have e1 : meanSq g h 0 k = (((∑' N : ZeroSum (ZMod L × ZMod L), ρ N * f N) /
      ∑' N : ZeroSum (ZMod L × ZMod L), ρ N : ℝ) : ℂ) := by
    simp only [meanSq, electricMean, hw, ofReal_div, ofReal_tsum, ofReal_mul, f]
  have e2 : meanSqMul g h 0 k k = (((∑' N : ZeroSum (ZMod L × ZMod L), ρ N * (f N * f N)) /
      ∑' N : ZeroSum (ZMod L × ZMod L), ρ N : ℝ) : ℂ) := by
    simp only [meanSqMul, electricMean, hw, ofReal_div, ofReal_tsum, ofReal_mul, f]
  have hS : 0 < ∑' N : ZeroSum (ZMod L × ZMod L), ρ N :=
    s0.tsum_pos (fun N ↦ (hρ _).le) ⟨0, by simp⟩ (hρ _)
  -- the mean is positive
  obtain ⟨p, hp⟩ := exists_wave_ne_one hk
  have hN : 0 < f (Pi.single p 1 - Pi.single 0 1) := by
    have h1 : SquareTorus.fourier (fun q ↦ (((Pi.single p 1 - Pi.single 0 1 : ZMod L × ZMod L → ℤ) q
        : ℤ) : ℂ)) k =
        (L : ℂ)⁻¹ * (wave k p - 1) := by
      simp [SquareTorus.fourier, Pi.single_apply, mul_sub, sum_sub_distrib]
    simp only [f, h1]
    have : (L : ℂ)⁻¹ * (wave k p - 1) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L))) (sub_ne_zero.mpr hp)
    positivity
  have h1 : 0 < ∑' N : ZeroSum (ZMod L × ZMod L), ρ N * f N :=
    s1.tsum_pos (fun N ↦ mul_nonneg (hρ _).le (sq_nonneg _))
      ⟨Pi.single p 1 - Pi.single 0 1, by simp⟩ (mul_pos (hρ _) hN)
  set S := ∑' N : ZeroSum (ZMod L × ZMod L), ρ N
  set S1 := ∑' N : ZeroSum (ZMod L × ZMod L), ρ N * f N
  set S2 := ∑' N : ZeroSum (ZMod L × ZMod L), ρ N * (f N * f N)
  set a := S1 / S with ha
  have ha0 : 0 < a := div_pos h1 hS
  have h2 : HasSum (fun N : ZeroSum (ZMod L × ZMod L) ↦ ρ N * (f N - a) ^ 2)
      (S2 + -2 * a * S1 + a ^ 2 * S) :=
    (((s2.hasSum.add (s1.hasSum.mul_left (-2 * a))).add (s0.hasSum.mul_left (a ^ 2)))).congr_fun
      fun N ↦ by ring
  have h3 : 0 < S2 + -2 * a * S1 + a ^ 2 * S := by
    rw [← h2.tsum_eq]
    refine h2.summable.tsum_pos (fun N ↦ mul_nonneg (hρ _).le (sq_nonneg _)) ⟨0, by simp⟩ ?_
    have : f 0 = 0 := by simp [f, SquareTorus.fourier]
    simp only [this, zero_sub, neg_sq]
    exact mul_pos (hρ _) (pow_pos ha0 2)
  rw [e1, e2, ← ofReal_mul, ← ofReal_sub, ofReal_ne_zero]
  have h4 : S2 / S - a * a = (S2 + -2 * a * S1 + a ^ 2 * S) / S := by
    rw [ha]
    field_simp
    ring
  rw [h4]
  exact (div_pos h3 hS).ne'

/-- **The printed Gram matrix is false** without static charges: at `k = k'` the printed bracket,
with `- 4 r r'`, gives a wrong value for all parameters with `γ_k^I ≠ 0`. Source of the printed
form: arXiv:2006.10038v2, lines 901–905. -/
theorem gram_ne_printed (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k)
    {k : ZMod L × ZMod L} (hk : k ≠ 0) (hhk : h k ≠ 0) :
    gram g h 0 k k ≠ π ^ 2 / 4 * mult k * mult k *
        (meanSqMul g h 0 k k - meanSq g h 0 k * meanSq g h 0 k) *
        ((1 - (h k / g k) ^ 2) * (1 - (h k / g k) ^ 2) - 4 * (h k / g k) * (h k / g k) +
          2 * I * (h k / g k) * (1 - (h k / g k) ^ 2) -
          2 * I * (1 - (h k / g k) ^ 2) * (h k / g k)) + gramDiag g h 0 k := by
  have hv := variance_ne_zero hg hh h0 hk
  have hgk : (g k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h0 k hk).ne'
  have hhk' : (h k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hhk
  have hm : (mult k : ℂ) ≠ 0 := by rw [mult]; split_ifs <;> simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [gram_eq hg hh h0 0 hk hk, ite_eq_left (Or.inl rfl)]
  intro h1
  have h2 : π ^ 2 / 4 * mult k * mult k *
      (meanSqMul g h 0 k k - meanSq g h 0 k * meanSq g h 0 k) * (8 * (h k / g k) ^ 2) = 0 := by
    linear_combination h1
  have h3 : π ^ 2 / 4 * mult k * mult k *
      (meanSqMul g h 0 k k - meanSq g h 0 k * meanSq g h 0 k) * (8 * (h k / g k : ℂ) ^ 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hm) hm) hv) ?_
    · exact div_ne_zero (pow_ne_zero 2 hπ) (by norm_num)
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (div_ne_zero hhk' hgk))
  exact h3 h2

end CompactQED

end LGT
