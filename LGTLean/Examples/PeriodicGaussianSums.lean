/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusPoisson
import LGTLean.Net.ZeroSumLattice

/-!
# The infinite sums of the periodic Gaussian states of compact QED

The variational states of Bender, Emonts, Zohar and Cirac, *Real-time dynamics in 2+1d compact QED
using complex periodic Gaussian states*, arXiv:2006.10038v2, have expectation values that are ratios
of infinite sums over the integer configurations on the plaquettes of an `L × L` torus. The source
gives each of them twice, for large and for small widths `γ_k`: as a sum over the configurations
with `Σ_p N_p = 0`, and by Poisson summation as a sum over the configurations modulo constants.
Both forms are related here for every `L`, all widths `γ_k = γ_{-k} > 0` and every real shift `ε`.

* `LGT.PeriodicGaussian.exists_tsum_eq`: the Poisson summation, without and with a factor `|N_k|²`.
* `LGT.PeriodicGaussian.electric_eq`: the second form of `⟨|N_k|²⟩`; the print has a superfluous
  factor `4 - 2 cos(2πk₁/L) - 2 cos(2πk₂/L)` in one term
  (`LGT.PeriodicGaussian.electric_ne_printed`, `LGT.PeriodicGaussian.exists_symbol_ne_one`).
* `LGT.PeriodicGaussian.magnetic_eq`: the second form of `⟨(-1)^{N_p}⟩`; the phase in the Fourier
  components of `½ δ_p` has the wrong sign in the print
  (`LGT.PeriodicGaussian.exists_magnetic_ne_printed`).
* `LGT.PeriodicGaussian.magnetic_moment_eq`: the second form of `⟨(-1)^{N_p} |N_k|²⟩`; the print
  omits one term (`LGT.PeriodicGaussian.magnetic_moment_ne_printed`).

The source sets `γ_0⁻¹ = 0` in the second forms (line 279), and `N_{k=0} = 0` in the first ones; the
sums over `k` are over `k ≠ 0` here.

**Local fix (Poisson summation):** the three corrections are described in
`docs/paper-gaps/bezc20_poisson_summation_electric.tex`,
`docs/paper-gaps/bezc20_half_shift_phase.tex` and
`docs/paper-gaps/bezc20_magnetic_second_moment.tex`.

**Scope restriction (real widths):** the expectation values with `(-1)^{N_p}` are taken for
`γ_k^I = 0`, where the factor `cosh(π Σ_k Re(N_k b_k))` of the source is one. The printed formulas
are refuted there already.
-/

open Complex Matrix ManyBody.GaussianSum LGT.SquareTorus
open scoped Real

noncomputable section

namespace LGT

namespace PeriodicGaussian

variable {L : ℕ} [NeZero L]

/-- The quadratic form `Σ_{k ≠ 0} g_k |X_k|²` as a matrix. -/
def form (g : ZMod L × ZMod L → ℝ) : Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℂ :=
  of fun p q ↦ ((L : ℂ) ^ 2)⁻¹ * ∑ k, (if k = 0 then 0 else (g k : ℂ)) * SquareTorus.wave k (q - p)

theorem star_wave (k p : ZMod L × ZMod L) :
    star (SquareTorus.wave k p) = SquareTorus.wave k (-p) := by
  have h : -(k.1 * p.1 + k.2 * p.2) = k.1 * (-p).1 + k.2 * (-p).2 := by
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  rw [SquareTorus.wave, SquareTorus.wave, ← h, Complex.star_def, ← AddChar.map_neg_eq_conj]

theorem wave_neg (k p : ZMod L × ZMod L) :
    SquareTorus.wave (-k) p = SquareTorus.wave k (-p) := by
  rw [SquareTorus.wave_comm, ← star_wave, ← star_wave, SquareTorus.wave_comm]

theorem cast_ne_zero : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)

/-- Parseval's identity. -/
theorem dotProduct_eq (X Y : ZMod L × ZMod L → ℂ) :
    X ⬝ᵥ Y = ∑ k, SquareTorus.fourier X (-k) * SquareTorus.fourier Y k := by
  have h : ∀ k, SquareTorus.fourier X (-k) * SquareTorus.fourier Y k =
      ∑ p, ∑ q, ((L : ℂ) ^ 2)⁻¹ * (X p * Y q) * SquareTorus.wave k (q - p) := fun k ↦ by
    rw [SquareTorus.fourier, SquareTorus.fourier, mul_mul_mul_comm, Finset.sum_mul_sum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [sub_eq_neg_add, SquareTorus.wave_add_right, wave_neg]
    ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_wave, sub_eq_zero]
  have := cast_ne_zero (L := L)
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem fourier_form (g : ZMod L × ZMod L → ℝ) (X : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (form g *ᵥ X) k = (if k = 0 then 0 else (g k : ℂ)) * SquareTorus.fourier X k
        := by
  have h : ∀ p, SquareTorus.wave k p * (form g *ᵥ X) p = ∑ q, ∑ l, ((L : ℂ) ^ 2)⁻¹ *
      ((if l = 0 then 0 else (g l : ℂ)) * SquareTorus.wave l q * X q) *
        SquareTorus.wave p (k - l) := fun p ↦ by
    simp only [mulVec, dotProduct, form, of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sub_eq_add_neg q, SquareTorus.wave_add_right, sub_eq_add_neg k, SquareTorus.wave_add_right,
        ← wave_neg p, SquareTorus.wave_comm (-p),
      SquareTorus.wave_comm p k]
    ring
  rw [SquareTorus.fourier]
  rw [Finset.sum_congr rfl fun p _ ↦ h p, Finset.sum_comm, SquareTorus.fourier, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_wave, sub_eq_zero]
  have := cast_ne_zero (L := L)
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

theorem fourier_wave (k l : ZMod L × ZMod L) :
    SquareTorus.fourier (fun p ↦ (L : ℂ)⁻¹ * SquareTorus.wave k p) l = if l = -k then 1 else 0 := by
  have h : ∀ p, SquareTorus.wave l p * ((L : ℂ)⁻¹ * SquareTorus.wave k p) =
      (L : ℂ)⁻¹ * SquareTorus.wave (l + k) p := fun p ↦ by
    rw [SquareTorus.wave_comm (l + k), SquareTorus.wave_add_right, SquareTorus.wave_comm p,
        SquareTorus.wave_comm p]
    ring
  have hL := cast_ne_zero (L := L)
  simp only [SquareTorus.fourier, h, ← Finset.mul_sum, SquareTorus.sum_wave_right, ←
      eq_neg_iff_add_eq_zero]
  split_ifs
  · field_simp
  · rw [mul_zero, mul_zero]

theorem dotProduct_form (g : ZMod L × ZMod L → ℝ) (X Y : ZMod L × ZMod L → ℂ) :
    X ⬝ᵥ form g *ᵥ Y = ∑ k, (if k = 0 then 0 else (g k : ℂ)) * (SquareTorus.fourier X (-k) *
        SquareTorus.fourier Y k) := by
  rw [dotProduct_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fourier_form]; ring

theorem fourier_injective : Function.Injective (SquareTorus.fourier (L := L)) := fun X Y h ↦ by
  ext p
  have h1 := dotProduct_eq (Pi.single p 1) X
  have h2 := dotProduct_eq (Pi.single p 1) Y
  rw [h, ← h2] at h1
  simpa using h1

theorem fourier_neg_ofReal (x : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun p ↦ (x p : ℂ)) (-k) = star (SquareTorus.fourier (fun p ↦ (x p : ℂ)) k)
        := by
  simp only [SquareTorus.fourier, star_mul', star_sum, star_wave, wave_neg, star_inv₀, star_natCast,
    Complex.star_def, conj_ofReal]

/-- The quadratic form of a real vector. -/
theorem dotProduct_form_ofReal (g : ZMod L × ZMod L → ℝ) (x : ZMod L × ZMod L → ℝ) :
    (fun p ↦ (x p : ℂ)) ⬝ᵥ form g *ᵥ (fun p ↦ (x p : ℂ)) =
      ((∑ k ∈ Finset.univ.erase 0, g k * ‖SquareTorus.fourier (fun p ↦ (x p : ℂ)) k‖ ^ 2 : ℝ) : ℂ)
          := by
  rw [dotProduct_form, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  simp only [ite_true, zero_mul, zero_add]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk), fourier_neg_ofReal, Complex.star_def, conj_mul']

/-- The two quadratic forms with the widths `γ_k` and `γ_k⁻¹` are dual to each other. -/
theorem isDualPair {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k) (h1 : ∀ k, γ (-k) = γ k) :
    IsDualPair (form γ) (form fun k ↦ (γ k)⁻¹) := by
  have hs : ∀ g : ZMod L × ZMod L → ℝ, (∀ k, g (-k) = g k) → (form g).IsSymm := fun g hg ↦ by
    ext p q
    simp only [transpose_apply, form, of_apply]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod L × ZMod L))]
    simp only [Equiv.neg_apply, neg_eq_zero, hg, wave_neg, neg_sub]
  have hz : ∀ X : ZMod L × ZMod L → ℂ, SquareTorus.fourier X 0 = (L : ℂ)⁻¹ * ∑ p, X p := fun X ↦ by
    simp [SquareTorus.fourier, SquareTorus.wave]
  have h2 : ∀ k, SquareTorus.fourier (1 : ZMod L × ZMod L → ℂ) k = if k = 0 then (L : ℂ) else 0 :=
      fun k ↦ by
    have hL := cast_ne_zero (L := L)
    simp only [SquareTorus.fourier, Pi.one_apply, mul_one, SquareTorus.sum_wave_right]
    split_ifs
    · field_simp
    · rw [mul_zero]
  refine ⟨hs γ h1, fun x hx hx0 ↦ ?_, hs _ fun k ↦ by rw [h1], ?_, fun X ↦ ?_⟩
  · rw [dotProduct_form_ofReal, ofReal_re]
    obtain ⟨k, hk⟩ : ∃ k, SquareTorus.fourier (fun p ↦ (x p : ℂ)) k ≠ 0 := by
      by_contra! h
      refine hx0 (funext fun p ↦ ofReal_injective (congrFun (fourier_injective
        (a₁ := fun p ↦ (x p : ℂ)) (a₂ := fun _ ↦ ((0 : ℝ) : ℂ)) ?_) p))
      ext k
      rw [h k]
      simp [SquareTorus.fourier]
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hk (by rw [hz, ← ofReal_sum, hx]; simp)
    exact Finset.sum_pos' (fun l hl ↦ mul_nonneg (h0 l (Finset.ne_of_mem_erase hl)).le
      (sq_nonneg _)) ⟨k, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩,
        mul_pos (h0 k hk0) (pow_pos (norm_pos_iff.mpr hk) 2)⟩
  · refine fourier_injective (funext fun k ↦ ?_)
    rw [fourier_form, h2]
    split_ifs <;> simp [SquareTorus.fourier]
  · refine ⟨(L : ℂ)⁻¹ * SquareTorus.fourier X 0, fourier_injective (funext fun k ↦ ?_)⟩
    have h3 : SquareTorus.fourier (X - ((L : ℂ)⁻¹ * SquareTorus.fourier X 0) • 1) k =
        SquareTorus.fourier X k - (L : ℂ)⁻¹ * SquareTorus.fourier X 0 * SquareTorus.fourier 1 k :=
            by
      generalize (L : ℂ)⁻¹ * SquareTorus.fourier X 0 = a
      simp only [SquareTorus.fourier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Pi.one_apply, mul_one, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hL := cast_ne_zero (L := L)
    rw [h3, fourier_form, fourier_form, h2]
    by_cases hk : k = 0
    · subst hk
      simp only [ite_true]
      field_simp
      ring
    · have := ofReal_ne_zero.mpr (h0 k hk).ne'
      simp only [hk, ite_false]
      push_cast
      field_simp
      ring

/-! ### The sums of the source -/

/-- The weight `exp(-π Σ_{k ≠ 0} γ_k |N_k|² + 2πi Σ_p X_p N_p)` of a configuration of sum zero. -/
def fluxWeight (γ X : ZMod L × ZMod L → ℝ) (N : ZMod L × ZMod L → ℤ) : ℂ :=
  cexp (-π * (∑ k ∈ Finset.univ.erase 0, γ k * ‖SquareTorus.fourier (intVec N) k‖ ^ 2 : ℝ) +
    2 * π * I * ∑ p, X p * N p)

/-- The weight `exp(-π Σ_{k ≠ 0} |M_k - X_k|² / γ_k)` of a configuration modulo constants. -/
def heightWeight (γ X : ZMod L × ZMod L → ℝ) (M : ZMod L × ZMod L → ℤ) : ℝ :=
  Real.exp (-π * ∑ k ∈ Finset.univ.erase 0,
    ‖SquareTorus.fourier (fun p ↦ ((M p - X p : ℝ) : ℂ)) k‖ ^ 2 / γ k)

omit [NeZero L] in
theorem intVec_eq (N : ZMod L × ZMod L → ℤ) : intVec N = fun p ↦ ((N p : ℝ) : ℂ) := by
  ext p; simp [intVec]

omit [NeZero L] in
theorem intVec_sub (X : ZMod L × ZMod L → ℝ) (M : ZMod L × ZMod L → ℤ) :
    intVec M - (fun p ↦ (X p : ℂ)) = fun p ↦ ((M p - X p : ℝ) : ℂ) := by
  ext p; simp [intVec]

theorem wave_form (γ X : ZMod L × ZMod L → ℝ) (N : ZMod L × ZMod L → ℤ) :
    ManyBody.GaussianSum.wave (form γ) (fun p ↦ (X p : ℂ)) N = fluxWeight γ X N := by
  rw [ManyBody.GaussianSum.wave, fluxWeight, intVec_eq, dotProduct_form_ofReal]
  congr 2
  push_cast
  simp only [dotProduct, mul_comm]

theorem dualTerm_form (γ X : ZMod L × ZMod L → ℝ) (M : ZMod L × ZMod L → ℤ) :
    dualTerm (form fun k ↦ (γ k)⁻¹) (fun p ↦ (X p : ℂ)) M = heightWeight γ X M := by
  rw [dualTerm, intVec_sub, dotProduct_form_ofReal, heightWeight]
  push_cast
  simp only [div_eq_inv_mul]

variable {γ : ZMod L × ZMod L → ℝ} (h0 : ∀ k ≠ 0, 0 < γ k) (h1 : ∀ k, γ (-k) = γ k)

include h0 h1

/-- **The Poisson summation of the source**, without and with a factor `|N_k|²`, for every real
shift `X`. -/
theorem exists_tsum_eq : ∃ c : ℂ, c ≠ 0 ∧ ∀ X : ZMod L × ZMod L → ℝ,
    (∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ X N.val =
      c * ((∑' q : ModConst (ZMod L × ZMod L), heightWeight γ X q.out : ℝ) : ℂ)) ∧
    ∀ k ≠ 0, ∑' N : ZeroSum (ZMod L × ZMod L),
        fluxWeight γ X N.val * (‖SquareTorus.fourier (intVec N.val) k‖ ^ 2 : ℝ) =
      c * (((2 * π * γ k)⁻¹ * ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ X q.out -
        (γ k ^ 2)⁻¹ * ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ X q.out *
          ‖SquareTorus.fourier (fun p ↦ ((q.out p - X p : ℝ) : ℂ)) k‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨c, hc, h⟩ := (isDualPair h0 h1).exists_tsum_eq
  have hN := intVec_eq (L := L)
  have hw := wave_form γ
  have hy := intVec_sub (L := L)
  have hd := dualTerm_form γ
  have hU : ∀ (Y : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L), k ≠ 0 →
      Y ⬝ᵥ form (fun k ↦ (γ k)⁻¹) *ᵥ (fun p ↦ (L : ℂ)⁻¹ * SquareTorus.wave k p) =
        (γ k : ℂ)⁻¹ * SquareTorus.fourier Y k := fun Y k hk ↦ by
    rw [dotProduct_form]
    simp only [fourier_wave, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, neg_eq_zero, hk, ite_false, neg_neg, h1, ofReal_inv]
  have hF : ∀ (Y : ZMod L × ZMod L → ℂ) (k : ZMod L × ZMod L),
      Y ⬝ᵥ (fun p ↦ (L : ℂ)⁻¹ * SquareTorus.wave k p) = SquareTorus.fourier Y k := fun Y k ↦ by
    rw [SquareTorus.fourier, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  refine ⟨c, hc, fun X ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
  · simpa only [hw, hd, ofReal_tsum] using (h fun p ↦ (X p : ℂ)).1
  · have h2 := (h fun p ↦ (X p : ℂ)).2 (fun p ↦ (L : ℂ)⁻¹ * SquareTorus.wave k p)
      (fun p ↦ (L : ℂ)⁻¹ * SquareTorus.wave (-k) p)
    have h3 := fourier_wave k (-k)
    simp only [hU _ k hk, hU _ (-k) (neg_ne_zero.mpr hk), h1, hF, hw, hd, hy, ite_true] at h2 h3
    have hz : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, mul_conj']; push_cast; rfl
    have h4 : ∀ N : ZeroSum (ZMod L × ZMod L), SquareTorus.fourier (intVec N.val) k *
        SquareTorus.fourier (intVec N.val) (-k) * fluxWeight γ X N.val =
          fluxWeight γ X N.val * (‖SquareTorus.fourier (intVec N.val) k‖ ^ 2 : ℝ) := fun N ↦ by
      rw [hN, fourier_neg_ofReal, hz, mul_comm]
    have h5 : ∀ q : ModConst (ZMod L × ZMod L),
        (γ k : ℂ)⁻¹ * SquareTorus.fourier (fun p ↦ ((q.out p - X p : ℝ) : ℂ)) k *
          ((γ k : ℂ)⁻¹ * SquareTorus.fourier (fun p ↦ ((q.out p - X p : ℝ) : ℂ)) (-k)) *
            (heightWeight γ X q.out : ℂ) = (((γ k ^ 2)⁻¹ * (heightWeight γ X q.out *
              ‖SquareTorus.fourier (fun p ↦ ((q.out p - X p : ℝ) : ℂ)) k‖ ^ 2) : ℝ) : ℂ) := fun q ↦
                  by
      rw [fourier_neg_ofReal, mul_mul_mul_comm, hz]
      push_cast
      ring
    rw [← tsum_congr h4, h2, tsum_congr h5, h3, ← ofReal_tsum, ← ofReal_tsum, tsum_mul_left]
    push_cast
    ring

theorem summable_fluxWeight (X : ZMod L × ZMod L → ℝ) :
    Summable fun N : ZeroSum (ZMod L × ZMod L) ↦ fluxWeight γ X N.val :=
  ((isDualPair h0 h1).summable fun p ↦ (X p : ℂ)).1.congr fun _ ↦ wave_form γ X _

theorem tsum_heightWeight_pos (X : ZMod L × ZMod L → ℝ) :
    0 < ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ X q.out := by
  have h : Summable fun q : ModConst (ZMod L × ZMod L) ↦ heightWeight γ X q.out :=
    Complex.summable_ofReal.mp
      (((isDualPair h0 h1).summable fun p ↦ (X p : ℂ)).2.congr fun _ ↦ dualTerm_form γ X _)
  exact h.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- **The electric energy**: the second form of `⟨|N_k|²⟩` in `elinfinitesum` of
arXiv:2006.10038v2, lines 306–312, without the factor `4 - 2 cos(2πk₁/L) - 2 cos(2πk₂/L)`. -/
theorem electric_eq (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    (∑' N : ZeroSum (ZMod L × ZMod L),
        fluxWeight γ ε N.val * (‖SquareTorus.fourier (intVec N.val) k‖ ^ 2 : ℝ)) /
      ∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ ε N.val =
    (((2 * π * γ k)⁻¹ - (γ k ^ 2)⁻¹ * ((∑' q : ModConst (ZMod L × ZMod L),
      heightWeight γ ε q.out * ‖SquareTorus.fourier (fun p ↦ ((q.out p - ε p : ℝ) : ℂ)) k‖ ^ 2) /
        ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out) : ℝ) : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_tsum_eq h0 h1
  have hs := (tsum_heightWeight_pos h0 h1 ε).ne'
  rw [(h ε).1, (h ε).2 k hk, mul_div_mul_left _ _ hc, ← ofReal_div]
  congr 1
  field_simp

/-- The printed second form of `elinfinitesum`, with the factor of the lattice Laplacian, is wrong
for every `k ≠ 0` at which that factor is not one. -/
theorem electric_ne_printed (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L} (hk : k ≠ 0)
    (hs : symbol k ≠ 1) :
    (∑' N : ZeroSum (ZMod L × ZMod L),
        fluxWeight γ ε N.val * (‖SquareTorus.fourier (intVec N.val) k‖ ^ 2 : ℝ)) /
      ∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ ε N.val ≠
    (((2 * π * γ k)⁻¹ * symbol k - (γ k ^ 2)⁻¹ * ((∑' q : ModConst (ZMod L × ZMod L),
      heightWeight γ ε q.out * ‖SquareTorus.fourier (fun p ↦ ((q.out p - ε p : ℝ) : ℂ)) k‖ ^ 2) /
        ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out) : ℝ) : ℂ) := by
  rw [electric_eq h0 h1 ε hk, Ne, ofReal_inj, sub_left_inj, eq_comm, mul_eq_left₀]
  · exact hs
  · have := h0 k hk
    positivity

omit h0 h1 in
/-- On every torus with `L ≠ 1` the factor differs from one at some `k ≠ 0`. -/
theorem exists_symbol_ne_one (hL : L ≠ 1) : ∃ k : ZMod L × ZMod L, k ≠ 0 ∧ symbol k ≠ 1 := by
  have : Fact (1 < L) := ⟨by have := NeZero.ne L; omega⟩
  by_contra! h
  have h2 := h (1, 0) (by simp)
  have h3 := h (1, 1) (by simp)
  simp only [symbol, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at h2 h3
  linarith

/-- The weight `exp(-π Σ_{k ≠ 0} |N_k - ε_k - (2L)⁻¹ e^{i p·k}|² / γ_k)`. -/
def shiftWeight (γ ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) (M : ZMod L × ZMod L → ℤ) : ℝ :=
  Real.exp (-π * ∑ k ∈ Finset.univ.erase 0, ‖SquareTorus.fourier (fun q ↦ ((M q - ε q : ℝ) : ℂ)) k -
    (2 * L : ℂ)⁻¹ * SquareTorus.wave k p‖ ^ 2 / γ k)

omit h0 h1 in
theorem fourier_sub_half (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L)
    (M : ZMod L × ZMod L → ℤ) (k : ZMod L × ZMod L) :
    SquareTorus.fourier (fun q ↦ ((M q - (ε q + if q = p then 1 / 2 else 0) : ℝ) : ℂ)) k =
      SquareTorus.fourier (fun q ↦ ((M q - ε q : ℝ) : ℂ)) k - (2 * L : ℂ)⁻¹ * SquareTorus.wave k p
          := by
  have h : ∀ q, SquareTorus.wave k q * ((M q - (ε q + if q = p then 1 / 2 else 0) : ℝ) : ℂ) =
      SquareTorus.wave k q * ((M q - ε q : ℝ) : ℂ) -
        if q = p then SquareTorus.wave k q / 2 else 0 := fun q ↦ by
    split_ifs <;> push_cast <;> ring
  rw [SquareTorus.fourier, Finset.sum_congr rfl fun q _ ↦ h q, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' _ p, ite_eq_left (Finset.mem_univ p), SquareTorus.fourier, mul_inv]
  ring

omit h0 h1 in
theorem shiftWeight_eq (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L)
    (M : ZMod L × ZMod L → ℤ) :
    shiftWeight γ ε p M = heightWeight γ (fun q ↦ ε q + if q = p then 1 / 2 else 0) M := by
  simp only [shiftWeight, heightWeight, fourier_sub_half]

omit h0 h1 in
theorem fluxWeight_half (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L)
    (N : ZMod L × ZMod L → ℤ) :
    fluxWeight γ (fun q ↦ ε q + if q = p then 1 / 2 else 0) N =
      (-1) ^ (N p) * fluxWeight γ ε N := by
  have h : ∑ q, (ε q + if q = p then 1 / 2 else 0) * (N q : ℝ) = ∑ q, ε q * N q + N p / 2 := by
    have h2 : ∀ q, (ε q + if q = p then 1 / 2 else 0) * (N q : ℝ) =
        ε q * N q + if q = p then (N q : ℝ) / 2 else 0 := fun q ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun q _ ↦ h2 q, Finset.sum_add_distrib, Finset.sum_ite_eq' _ p,
      ite_eq_left (Finset.mem_univ p)]
  rw [fluxWeight, fluxWeight, h, ← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The magnetic energy** for `γ^I = 0`: the second form of `maginfinitesum` of
arXiv:2006.10038v2, line 312, with the Fourier components `(2L)⁻¹ e^{+i p·k}` of `½ δ_p`. -/
theorem magnetic_eq (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) :
    (∑' N : ZeroSum (ZMod L × ZMod L), (-1) ^ (N.val p) * fluxWeight γ ε N.val) /
      ∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ ε N.val =
    (((∑' q : ModConst (ZMod L × ZMod L), shiftWeight γ ε p q.out) /
        ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out : ℝ) : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_tsum_eq h0 h1
  simp only [← fluxWeight_half, shiftWeight_eq, (h _).1]
  rw [mul_div_mul_left _ _ hc, ← ofReal_div]

/-- **The magnetic energy with a factor `|N_k|²`** for `γ^I = 0`, with the term
`(2πγ_k)⁻¹ ⟨(-1)^{N_p}⟩` that the print omits. Source: arXiv:2006.10038v2, lines 890–891. -/
theorem magnetic_moment_eq (ε : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L)
    {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    (∑' N : ZeroSum (ZMod L × ZMod L), (-1) ^ (N.val p) * fluxWeight γ ε N.val *
        (‖SquareTorus.fourier (intVec N.val) k‖ ^ 2 : ℝ)) /
      ∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ ε N.val =
    (((2 * π * γ k)⁻¹ * ((∑' q : ModConst (ZMod L × ZMod L), shiftWeight γ ε p q.out) /
        ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out) -
      (γ k ^ 2)⁻¹ * ((∑' q : ModConst (ZMod L × ZMod L), shiftWeight γ ε p q.out *
        ‖SquareTorus.fourier (fun r ↦ ((q.out r - ε r : ℝ) : ℂ)) k -
          (2 * L : ℂ)⁻¹ * SquareTorus.wave k p‖ ^ 2) /
        ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out) : ℝ) : ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_tsum_eq h0 h1
  simp only [← fluxWeight_half, shiftWeight_eq, (h _).1, (h _).2 k hk, fourier_sub_half]
  rw [mul_div_mul_left _ _ hc, ← ofReal_div]
  congr 1
  ring

/-- The printed second moment is wrong for `γ^I = 0`, `p = 0`, where the printed components of
`½ δ_p` are right, and every `ε` and `k ≠ 0`. -/
theorem magnetic_moment_ne_printed (ε : ZMod L × ZMod L → ℝ) {k : ZMod L × ZMod L} (hk : k ≠ 0) :
    (∑' N : ZeroSum (ZMod L × ZMod L), (-1) ^ (N.val 0) * fluxWeight γ ε N.val *
        (‖SquareTorus.fourier (intVec N.val) k‖ ^ 2 : ℝ)) /
      ∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ ε N.val ≠
    ((-(γ k ^ 2)⁻¹ * ((∑' q : ModConst (ZMod L × ZMod L), shiftWeight γ ε (-0) q.out *
        ‖SquareTorus.fourier (fun r ↦ ((q.out r - ε r : ℝ) : ℂ)) k -
          (2 * L : ℂ)⁻¹ * SquareTorus.wave k (-0)‖ ^ 2) /
        ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out) : ℝ) : ℂ) := by
  rw [magnetic_moment_eq h0 h1 ε 0 hk, Ne, ofReal_inj, neg_zero, neg_mul, sub_eq_neg_self]
  have h2 : 0 < ∑' q : ModConst (ZMod L × ZMod L), shiftWeight γ ε 0 q.out := by
    simp only [shiftWeight_eq]
    exact tsum_heightWeight_pos h0 h1 _
  have := h0 k hk
  have := tsum_heightWeight_pos h0 h1 ε
  positivity

/-- The sum without a shift is the largest one: it exceeds the real part of the sum with a shift
`X` whenever `Σ_p X_p N_p = 1 / 2` for some configuration `N`. -/
theorem re_tsum_fluxWeight_lt (X : ZMod L × ZMod L → ℝ) (N₀ : ZeroSum (ZMod L × ZMod L))
    (hN : ∑ p, X p * N₀.val p = 1 / 2) :
    (∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ X N.val).re <
      (∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ 0 N.val).re := by
  have h2 : ∀ (Y : ZMod L × ZMod L → ℝ) (N : ZMod L × ZMod L → ℤ), (fluxWeight γ Y N).re =
      Real.exp (-π * ∑ k ∈ Finset.univ.erase 0, γ k * ‖SquareTorus.fourier (intVec N) k‖ ^ 2) *
        Real.cos (2 * π * ∑ p, Y p * N p) := fun Y N ↦ by
    have h3 : ∀ a b : ℝ, -(π : ℂ) * a + 2 * π * I * b = (-π * a : ℝ) + (2 * π * b : ℝ) * I :=
      fun a b ↦ by push_cast; ring
    rw [fluxWeight, h3, Complex.exp_re]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add]
  rw [re_tsum (summable_fluxWeight h0 h1 X), re_tsum (summable_fluxWeight h0 h1 0)]
  refine Summable.tsum_lt_tsum (i := N₀) (fun N ↦ ?_) ?_
    (Complex.hasSum_re (summable_fluxWeight h0 h1 X).hasSum).summable
    (Complex.hasSum_re (summable_fluxWeight h0 h1 0).hasSum).summable
  · rw [h2, h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simpa using Real.cos_le_one _
  · rw [h2, h2, hN, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, Real.cos_zero, mul_one]
    linarith [Real.exp_pos (-π * ∑ k ∈ Finset.univ.erase 0, γ k *
      ‖SquareTorus.fourier (intVec N₀.val) k‖ ^ 2)]

/-- **The sign of the phase in the printed components of `½ δ_p` matters**: with `(2L)⁻¹ e^{-i p·k}`
the second form of `maginfinitesum` is wrong for every `p ≠ -p` and a suitable `ε`, already for
`γ^I = 0`. -/
theorem exists_magnetic_ne_printed {p : ZMod L × ZMod L} (hp : -p ≠ p) :
    ∃ ε : ZMod L × ZMod L → ℝ,
      (∑' N : ZeroSum (ZMod L × ZMod L), (-1) ^ (N.val p) * fluxWeight γ ε N.val) /
        ∑' N : ZeroSum (ZMod L × ZMod L), fluxWeight γ ε N.val ≠
      (((∑' q : ModConst (ZMod L × ZMod L), shiftWeight γ ε (-p) q.out) /
          ∑' q : ModConst (ZMod L × ZMod L), heightWeight γ ε q.out : ℝ) : ℂ) := by
  refine ⟨fun q ↦ -if q = -p then 1 / 2 else 0, fun h2 ↦ ?_⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp neg_zero
  have hs := (tsum_heightWeight_pos h0 h1 fun q ↦ -if q = -p then 1 / 2 else 0).ne'
  rw [magnetic_eq h0 h1, ofReal_inj, div_left_inj₀ hs] at h2
  simp only [shiftWeight_eq, neg_add_cancel] at h2
  obtain ⟨c, -, h⟩ := exists_tsum_eq h0 h1
  refine (re_tsum_fluxWeight_lt h0 h1 (fun q ↦ -(if q = -p then 1 / 2 else 0) +
    if q = p then 1 / 2 else 0) ⟨Pi.single p 1 - Pi.single 0 1, by simp⟩ ?_).ne ?_
  · have h3 : ∀ q, (-(if q = -p then 1 / 2 else 0) + if q = p then 1 / 2 else 0 : ℝ) *
        ((Pi.single p 1 - Pi.single 0 1 : ZMod L × ZMod L → ℤ) q : ℝ) =
          if q = p then 1 / 2 else 0 := fun q ↦ by
      by_cases h4 : q = p
      · subst h4
        simp [hp.symm, hp0]
      · by_cases h5 : q = -p
        · subst h5
          simp [hp, hp0]
        · simp [h4, h5]
    rw [Finset.sum_congr rfl fun q _ ↦ h3 q]
    simp
  · rw [(h _).1, (h _).1, h2]
    rfl

end PeriodicGaussian

end LGT

end
