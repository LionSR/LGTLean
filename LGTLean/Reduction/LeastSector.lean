/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensity
import LGTLean.Reduction.GroundStateBox
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The sector of least energy of an abelian theory

Let `A` be a finite commutative group of configurations, such as the fluxes `E → ℤ_N` of a `ℤ_N`
gauge theory, and let on `ℓ²(A)`

`H = d + Σ_k (c_k T_{w_k} + h.c.)`, `d(a) = c₀ - Σ_j α_j Re χ_j(a)`, `α_j ≥ 0`,

`T_w` the translation by `w` and `χ_j` characters of `A`; the electric energy
`Σ_e (1 - cos(2πl_e/N))` is of this form. Let `Z` be a group of characters that are trivial on all
`w_k`, such as the gauge transformations. They commute with `H`, and their joint eigenspaces are the
sectors of `H`. **The least energy is that of the sector in which all `ζ ∈ Z` are trivial**
(`LGT.FluxTail.groundEnergy_trivialSector`), for a gauge theory the sector without static charges.
The signs of the `c_k` play no role.

*The argument.* The Fourier transform sends `T_w` to the multiplication by a phase and `χ_j` to the
translation by `χ_j`. In the variables of the characters `H` is a kinetic energy with nonpositive
matrix elements plus a potential that is invariant under the translations by `Z`. Replacing the
Fourier transform `f` of a state by

`η ↦ (Σ_{ζ ∈ Z} |f(η + ζ)|²)^{1/2}`

leaves the potential energy unchanged and does not raise the kinetic energy, by the inequality of
Cauchy and Schwarz, and the result is invariant under the translations by `Z`
(`LGT.FluxTail.exists_trivialSector`). This is the diamagnetic inequality: without the average, with
`|f|` in place of `f`, it is the statement that the ground state may be chosen nonnegative.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

The same argument bounds the energy from below when the characters `χ_j` in the diagonal term are
multiplied by phases, for a gauge theory a background electric field; the Fourier transform of a
state then enters with phases, which the absolute values remove.

## Main results

* `LGT.FluxTail.exists_trivialSector` — the state of the trivial sector made from any state.
* `LGT.FluxTail.groundEnergy_trivialSector_mul_le`,
  `LGT.FluxTail.groundEnergy_univ_mul_le_of_phases` — **phases in the diagonal term do not lower the
  energy**.
* `LGT.FluxTail.groundEnergy_trivialSector`, `LGT.FluxTail.groundEnergy_subgroup` — **the least
  energy is that of the trivial sector**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-! ### The Fourier transform on a finite commutative group -/

/-- The sum `Σ_a ψ(a) η(a)`. -/
def dft (ψ : A → ℂ) (η : AddChar A ℂ) : ℂ :=
  ∑ a, ψ a * η a

theorem sum_conj_dft_mul_dft (ψ χ : A → ℂ) :
    ∑ η, conj (dft ψ η) * dft χ η = Fintype.card A * ∑ a, conj (ψ a) * χ a := by
  classical
  have h1 : ∀ η : AddChar A ℂ, conj (dft ψ η) * dft χ η =
      ∑ a, ∑ b, conj (ψ a) * χ b * η (b - a) := fun η ↦ by
    rw [dft, dft, map_sum, sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [sum_eq_single a]
  · rw [ite_eq_left rfl]
    ring
  · intro b _ hb
    rw [ite_eq_right hb, mul_zero]
  · simp

theorem dft_translate (ψ : A → ℂ) (w : A) (η : AddChar A ℂ) :
    dft (fun a ↦ ψ (a + w)) η = η (-w) * dft ψ η := by
  rw [dft, dft, mul_sum, ← Equiv.sum_comp (Equiv.addRight w) fun a ↦ η (-w) * (ψ a * η a)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Equiv.coe_addRight, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have h : conj (η w) * η w = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  linear_combination (-(ψ (a + w) * η a)) * h

theorem dft_mul_char (ψ : A → ℂ) (χ η : AddChar A ℂ) :
    dft (fun a ↦ χ a * ψ a) η = dft ψ (χ + η) := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [AddChar.add_apply]
  ring

/-- The function with a given Fourier transform. -/
def invDft (h : AddChar A ℂ → ℂ) (a : A) : ℂ :=
  (Fintype.card A : ℂ)⁻¹ * ∑ η, h η * η (-a)

theorem dft_invDft (h : AddChar A ℂ → ℂ) : dft (invDft h) = h := by
  classical
  funext ζ
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ a, invDft h a * ζ a = ∑ η, (Fintype.card A : ℂ)⁻¹ * h η * (ζ - η) a := fun a ↦ by
    rw [invDft, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply]
    ring
  rw [dft]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_eq_ite, sub_eq_zero]
  rw [sum_eq_single ζ]
  · rw [ite_eq_left rfl]
    field_simp
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), mul_zero]
  · simp

/-! ### The state of the trivial sector -/

/-- **The state of the trivial sector made from any state.** Let `Z` be a group of characters of a
finite commutative group `A`. For every `ψ` there is a `φ` supported where all `ζ ∈ Z` are trivial
with the same correlations as `√|Z| ψ` at all distances on which `Z` is trivial, and with the mean
of the real part of any character no smaller than the modulus of its mean in `√|Z| ψ`. -/
theorem exists_trivialSector (Z : AddSubgroup (AddChar A ℂ)) [Fintype Z] (ψ : A → ℂ) :
    ∃ φ : A → ℂ, (∀ a, φ a ≠ 0 → ∀ ζ ∈ Z, ζ a = 1) ∧
      (∀ w, (∀ ζ ∈ Z, ζ w = 1) → ∑ a, conj (φ a) * φ (a + w) =
        Fintype.card Z * ∑ a, conj (ψ a) * ψ (a + w)) ∧
      ∀ χ : AddChar A ℂ, Fintype.card Z * ‖∑ a, χ a * ‖ψ a‖ ^ 2‖ ≤
        ∑ a, (χ a).re * ‖φ a‖ ^ 2 := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hA' : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set H : AddChar A ℂ → ℝ := fun η ↦ √(∑ ζ : Z, ‖dft ψ (η + ζ)‖ ^ 2) with hH
  have hH0 : ∀ η, 0 ≤ H η := fun η ↦ Real.sqrt_nonneg _
  have hHsq : ∀ η, H η ^ 2 = ∑ ζ : Z, ‖dft ψ (η + ζ)‖ ^ 2 := fun η ↦
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)
  have hHinv : ∀ η (ζ : Z), H (η + ζ) = H η := fun η ζ ↦ by
    rw [hH]
    refine congrArg _ ?_
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft ζ) fun ζ' : Z ↦ ‖dft ψ (η + ζ')‖ ^ 2)
    refine sum_congr rfl fun ζ' _ ↦ ?_
    rw [Equiv.coe_addLeft, AddSubgroup.coe_add, add_assoc]
  set φ : A → ℂ := invDft fun η ↦ H η with hφ
  have hφd : ∀ η, dft φ η = H η := fun η ↦ congrFun (dft_invDft _) η
  refine ⟨φ, fun a ha ζ hζ ↦ ?_, fun w hw ↦ ?_, fun χ ↦ ?_⟩
  · -- the support
    have h1 : φ a = ζ (-a) * φ a := by
      conv_lhs => rw [hφ, invDft, ← Equiv.sum_comp (Equiv.addRight ζ)]
      rw [hφ, invDft, mul_left_comm]
      refine congrArg _ ?_
      rw [mul_sum]
      refine sum_congr rfl fun η _ ↦ ?_
      rw [Equiv.coe_addRight, hHinv η ⟨ζ, hζ⟩, AddChar.add_apply]
      ring
    have h2 : ζ (-a) = 1 := mul_right_cancel₀ ha (by rw [one_mul, ← h1])
    rwa [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff] at h2
  · -- the correlations
    have h1 : ∀ χ : A → ℂ, (Fintype.card A : ℂ) * ∑ a, conj (χ a) * χ (a + w) =
        ∑ η : AddChar A ℂ, η (-w) * (‖dft χ η‖ : ℂ) ^ 2 := fun χ ↦ by
      rw [← sum_conj_dft_mul_dft χ fun a ↦ χ (a + w)]
      refine sum_congr rfl fun η _ ↦ ?_
      rw [dft_translate, ← Complex.conj_mul']
      ring
    refine mul_left_cancel₀ hA' ?_
    rw [h1, mul_left_comm, h1]
    have h2 : ∀ ζ : Z, ∑ η : AddChar A ℂ, η (-w) * (‖dft ψ (η + ζ)‖ : ℂ) ^ 2 =
        ∑ η : AddChar A ℂ, η (-w) * (‖dft ψ η‖ : ℂ) ^ 2 := fun ζ ↦ by
      rw [← Equiv.sum_comp (Equiv.addRight (ζ : AddChar A ℂ)) fun η ↦
        η (-w) * (‖dft ψ η‖ : ℂ) ^ 2]
      refine sum_congr rfl fun η _ ↦ ?_
      rw [Equiv.coe_addRight, AddChar.add_apply, AddChar.map_neg_eq_conj (ζ : AddChar A ℂ),
        hw ζ ζ.property, map_one, mul_one]
    calc _ = ∑ η : AddChar A ℂ, ∑ ζ : Z, η (-w) * (‖dft ψ (η + ζ)‖ : ℂ) ^ 2 :=
          sum_congr rfl fun η _ ↦ by
            rw [hφd, Complex.norm_real, Real.norm_of_nonneg (hH0 η), ← mul_sum]
            congr 1
            exact_mod_cast hHsq η
      _ = _ := by
          rw [sum_comm, sum_congr rfl fun ζ _ ↦ h2 ζ, sum_const, card_univ, nsmul_eq_mul]
  · -- the characters
    have h0 : ∀ θ : A → ℂ, Fintype.card A * ∑ a, χ a * (‖θ a‖ : ℂ) ^ 2 =
        ∑ η, conj (dft θ η) * dft θ (χ + η) := fun θ ↦ by
      have h2 := sum_conj_dft_mul_dft θ fun a ↦ χ a * θ a
      simp_rw [dft_mul_char] at h2
      rw [h2]
      refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
      rw [mul_left_comm, Complex.conj_mul']
    have h1 : ∀ θ : A → ℂ, Fintype.card A * ∑ a, (χ a).re * ‖θ a‖ ^ 2 =
        (∑ η, conj (dft θ η) * dft θ (χ + η)).re := fun θ ↦ by
      rw [← h0, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      exact sum_congr rfl fun a _ ↦ by rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    have h1' : Fintype.card A * ‖∑ a, χ a * (‖ψ a‖ : ℂ) ^ 2‖ =
        ‖∑ η, conj (dft ψ η) * dft ψ (χ + η)‖ := by
      rw [← h0, norm_mul, Complex.norm_natCast]
    refine le_of_mul_le_mul_left ?_ hA
    rw [mul_left_comm, h1', h1]
    have h3 : (∑ η, conj (dft φ η) * dft φ (χ + η)).re = ∑ η, H η * H (χ + η) := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun η _ ↦ ?_
      rw [hφd, hφd, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : ∀ ζ : Z, ∑ η, ‖dft ψ (η + ζ)‖ * ‖dft ψ (χ + η + ζ)‖ =
        ∑ η, ‖dft ψ η‖ * ‖dft ψ (χ + η)‖ := fun ζ ↦ by
      rw [← Equiv.sum_comp (Equiv.addRight (ζ : AddChar A ℂ)) fun η ↦
        ‖dft ψ η‖ * ‖dft ψ (χ + η)‖]
      exact sum_congr rfl fun η _ ↦ by rw [Equiv.coe_addRight, add_assoc]
    rw [h3]
    calc _ ≤ Fintype.card Z * ∑ η, ‖dft ψ η‖ * ‖dft ψ (χ + η)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun η _ ↦ ?_))
          rw [norm_mul, RCLike.norm_conj]
      _ = ∑ η, ∑ ζ : Z, ‖dft ψ (η + ζ)‖ * ‖dft ψ (χ + η + ζ)‖ := by
          rw [sum_comm, sum_congr rfl fun ζ _ ↦ h4 ζ, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          refine sum_le_sum fun η _ ↦ ?_
          refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (hH0 _) (hH0 _)) |>.2
          rw [mul_pow, hHsq, hHsq]
          exact sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### The least energy -/

variable {K : Type*} [Fintype K]

/-- The energy of a state on a finite group of configurations, for hopping terms given by
translations with constant coefficients. -/
theorem energy_eq_of_translations (𝓗 : HopData A K) {w : K → A} {c : K → ℂ}
    (hperm : ∀ k a, 𝓗.perm k a = a + w k) (hcoeff : ∀ k a, 𝓗.coeff k a = c k) (y : ℓ²(A, ℂ)) :
    energy 𝓗.diag (hoppingPart 𝓗) y = ∑ a, 𝓗.diag a * ‖y a‖ ^ 2 +
      (∑ k, (c k * ∑ a, conj (y a) * y (a + w k) +
        conj (c k) * ∑ a, conj (y a) * y (a + -w k))).re := by
  have hsymm : ∀ k a, (𝓗.perm k).symm a = a + -w k := fun k a ↦ by
    rw [Equiv.symm_apply_eq, hperm, neg_add_cancel_right]
  rw [energy, tsum_fintype, lp.inner_eq_tsum, tsum_fintype]
  congr 2
  have h1 : ∀ a, inner ℂ (y a) (hoppingPart 𝓗 y a) = ∑ k, (c k * (conj (y a) * y (a + w k)) +
      conj (c k) * (conj (y a) * y (a + -w k))) := fun a ↦ by
    rw [hoppingPart_apply, RCLike.inner_apply', mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff, hcoeff, hperm, hsymm]
    ring
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_add_distrib, mul_sum, mul_sum]

/-- **The diamagnetic inequality with phases.** On a finite commutative group `A` of configurations
let `H` have the diagonal term `c₀ - Σ_j α_j Re χ_j`, `α_j ≥ 0`, `χ_j` characters of `A`, and
hopping terms that are translations by `w_k` with constant coefficients of any phase. Let `Z` be a
group of characters that are trivial on all `w_k`. The least energy of `H` in the sector of the
configurations on which all `ζ ∈ Z` are trivial is a lower bound of the energy of every state, also
if the characters `χ_j` in the diagonal term are multiplied by numbers `u_j` with `|u_j| ≤ 1`. -/
theorem groundEnergy_trivialSector_mul_le {J : Type*} [Fintype J] (𝓗 : HopData A K) {w : K → A}
    {c : K → ℂ} (hperm : ∀ k a, 𝓗.perm k a = a + w k) (hcoeff : ∀ k a, 𝓗.coeff k a = c k) {c₀ : ℝ}
    {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) {χ : J → AddChar A ℂ}
    (hdiag : ∀ a, 𝓗.diag a = c₀ - ∑ j, α j * (χ j a).re) (Z : AddSubgroup (AddChar A ℂ))
    (hZ : ∀ ζ ∈ Z, ∀ k, ζ (w k) = 1) {u : J → ℂ} (hu : ∀ j, ‖u j‖ ≤ 1) (y : ℓ²(A, ℂ)) :
    groundEnergy 𝓗.diag (hoppingPart 𝓗) {a | ∀ ζ ∈ Z, ζ a = 1} * ‖y‖ ^ 2 ≤
      energy (fun a ↦ c₀ - ∑ j, α j * (u j * χ j a).re) (hoppingPart 𝓗) y := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  obtain ⟨d₀, hd0⟩ : ∃ d₀, ∀ a, d₀ ≤ 𝓗.diag a :=
    ⟨-∑ a, |𝓗.diag a|, fun a ↦ neg_le.1 ((neg_le_abs _).trans
      (single_le_sum (f := fun a ↦ |𝓗.diag a|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)))⟩
  obtain ⟨φ, hφs, hφw, hφχ⟩ := exists_trivialSector Z y
  set z : ℓ²(A, ℂ) := ⟨φ, memℓp_two_iff.2 (hasSum_fintype _).summable⟩ with hz
  have hzs : z ∈ trialStates {a | ∀ ζ ∈ Z, ζ a = 1} := ⟨Set.toFinite _, hφs⟩
  have hcard : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.2 Fintype.card_pos
  have hnorm : ‖z‖ ^ 2 = Fintype.card Z * ‖y‖ ^ 2 := by
    have h1 := congrArg Complex.re (hφw 0 fun ζ _ ↦ AddChar.map_zero_eq_one ζ)
    simp only [add_zero, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
    rw [← tsum_norm_sq, ← tsum_norm_sq, tsum_fintype, tsum_fintype]
    exact h1
  have henergy : energy 𝓗.diag (hoppingPart 𝓗) z ≤ Fintype.card Z *
      energy (fun a ↦ c₀ - ∑ j, α j * (u j * χ j a).re) (hoppingPart 𝓗) y := by
    have hy : energy (fun a ↦ c₀ - ∑ j, α j * (u j * χ j a).re) (hoppingPart 𝓗) y =
        ∑ a, (c₀ - ∑ j, α j * (u j * χ j a).re) * ‖y a‖ ^ 2 +
          (energy 𝓗.diag (hoppingPart 𝓗) y - ∑ a, 𝓗.diag a * ‖y a‖ ^ 2) := by
      rw [energy, energy, tsum_fintype, tsum_fintype, add_sub_cancel_left]
    rw [hy, energy_eq_of_translations 𝓗 hperm hcoeff, energy_eq_of_translations 𝓗 hperm hcoeff,
      add_sub_cancel_left, mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · have h2 : ∀ (v : J → ℂ) (x : A → ℂ), ∑ a, (c₀ - ∑ j, α j * (v j * χ j a).re) * ‖x a‖ ^ 2 =
          c₀ * ∑ a, ‖x a‖ ^ 2 - ∑ j, α j * (v j * ∑ a, χ j a * (‖x a‖ : ℂ) ^ 2).re := fun v x ↦ by
        have h3 : ∀ j, (v j * ∑ a, χ j a * (‖x a‖ : ℂ) ^ 2).re =
            ∑ a, (v j * χ j a).re * ‖x a‖ ^ 2 := fun j ↦ by
          rw [mul_sum, Complex.re_sum]
          exact sum_congr rfl fun a _ ↦ by
            rw [← mul_assoc, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
        simp_rw [h3, sub_mul, sum_mul, mul_sum]
        rw [sum_sub_distrib, sum_comm]
        simp_rw [mul_assoc]
      have h4 : ∀ a, 𝓗.diag a = c₀ - ∑ j, α j * (1 * χ j a).re := fun a ↦ by
        simp_rw [hdiag, one_mul]
      simp_rw [h4]
      rw [h2 (fun _ ↦ 1) z, h2 u y]
      have h5 : ∑ a, ‖z a‖ ^ 2 = Fintype.card Z * ∑ a, ‖y a‖ ^ 2 := by
        rwa [← tsum_norm_sq, ← tsum_norm_sq, tsum_fintype, tsum_fintype] at hnorm
      have h3 : ∑ j, Fintype.card Z * (α j * (u j * ∑ a, χ j a * (‖y a‖ : ℂ) ^ 2).re) ≤
          ∑ j, α j * (1 * ∑ a, χ j a * (‖z a‖ : ℂ) ^ 2).re := sum_le_sum fun j _ ↦ by
        rw [mul_left_comm, one_mul, Complex.re_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ ((hφχ (χ j)).trans (le_of_eq ?_))) (hα j)
        · refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) hcard.le
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hu j)
        · exact sum_congr rfl fun a _ ↦ by rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]; rfl
      rw [← mul_sum] at h3
      rw [h5]
      linarith
    · rw [← Complex.re_ofReal_mul, Complex.ofReal_natCast, mul_sum]
      refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
      have h4 := hφw (w k) fun ζ hζ ↦ hZ ζ hζ k
      have h5 := hφw (-w k) fun ζ hζ ↦ by
        rw [AddChar.map_neg_eq_conj, hZ ζ hζ k, map_one]
      change c k * ∑ a, conj (φ a) * φ (a + w k) + conj (c k) * ∑ a, conj (φ a) * φ (a + -w k) = _
      rw [h4, h5]
      ring
  have h6 := groundEnergy_mul_le hd0 (hoppingPart 𝓗) hzs
  rw [hnorm] at h6
  refine le_of_mul_le_mul_left ?_ hcard
  linarith

/-- **The least energy is that of the trivial sector.** On a finite commutative group `A` of
configurations let `H` have the diagonal term `c₀ - Σ_j α_j Re χ_j`, `α_j ≥ 0`, `χ_j` characters of
`A`, and hopping terms that are translations by `w_k` with constant coefficients of any phase. Let
`Z` be a group of characters that are trivial on all `w_k`. The least energy of `H` is attained in
the sector of the configurations on which all `ζ ∈ Z` are trivial. -/
theorem groundEnergy_trivialSector {J : Type*} [Fintype J] (𝓗 : HopData A K) {w : K → A} {c : K → ℂ}
    (hperm : ∀ k a, 𝓗.perm k a = a + w k) (hcoeff : ∀ k a, 𝓗.coeff k a = c k) {c₀ : ℝ} {α : J → ℝ}
    (hα : ∀ j, 0 ≤ α j) {χ : J → AddChar A ℂ}
    (hdiag : ∀ a, 𝓗.diag a = c₀ - ∑ j, α j * (χ j a).re) (Z : AddSubgroup (AddChar A ℂ))
    (hZ : ∀ ζ ∈ Z, ∀ k, ζ (w k) = 1) :
    groundEnergy 𝓗.diag (hoppingPart 𝓗) {a | ∀ ζ ∈ Z, ζ a = 1} =
      groundEnergy 𝓗.diag (hoppingPart 𝓗) Set.univ := by
  obtain ⟨d₀, hd0⟩ : ∃ d₀, ∀ a, d₀ ≤ 𝓗.diag a :=
    ⟨-∑ a, |𝓗.diag a|, fun a ↦ neg_le.1 ((neg_le_abs _).trans
      (single_le_sum (f := fun a ↦ |𝓗.diag a|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)))⟩
  refine le_antisymm (le_groundEnergy ⟨0, trivial⟩ fun y _ ↦ ?_)
    (groundEnergy_anti hd0 _ ⟨0, fun ζ _ ↦ AddChar.map_zero_eq_one ζ⟩ (Set.subset_univ _))
  have h := groundEnergy_trivialSector_mul_le 𝓗 hperm hcoeff hα hdiag Z hZ (u := fun _ ↦ 1)
    (fun _ ↦ norm_one.le) y
  rwa [show (fun a ↦ c₀ - ∑ j, α j * (1 * χ j a).re) = 𝓗.diag from
    funext fun a ↦ by simp_rw [hdiag, one_mul]] at h

/-- **The diamagnetic inequality with phases, over all sectors**
(`LGT.FluxTail.groundEnergy_trivialSector_mul_le`). -/
theorem groundEnergy_univ_mul_le_of_phases {J : Type*} [Fintype J] (𝓗 : HopData A K) {w : K → A}
    {c : K → ℂ} (hperm : ∀ k a, 𝓗.perm k a = a + w k) (hcoeff : ∀ k a, 𝓗.coeff k a = c k) {c₀ : ℝ}
    {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) {χ : J → AddChar A ℂ}
    (hdiag : ∀ a, 𝓗.diag a = c₀ - ∑ j, α j * (χ j a).re) {u : J → ℂ} (hu : ∀ j, ‖u j‖ ≤ 1)
    (y : ℓ²(A, ℂ)) : groundEnergy 𝓗.diag (hoppingPart 𝓗) Set.univ * ‖y‖ ^ 2 ≤
      energy (fun a ↦ c₀ - ∑ j, α j * (u j * χ j a).re) (hoppingPart 𝓗) y := by
  have h : ∀ ζ ∈ (⊥ : AddSubgroup (AddChar A ℂ)), ∀ k, ζ (w k) = 1 := fun ζ hζ k ↦ by
    rw [AddSubgroup.mem_bot.1 hζ, AddChar.zero_apply]
  rw [← groundEnergy_trivialSector 𝓗 hperm hcoeff hα hdiag ⊥ h]
  exact groundEnergy_trivialSector_mul_le 𝓗 hperm hcoeff hα hdiag ⊥ h hu y

/-- **The least energy is attained on every subgroup that contains the translations.** On a finite
commutative group `A` of configurations let `H` have the diagonal term `c₀ - Σ_j α_j Re χ_j`,
`α_j ≥ 0`, `χ_j` characters of `A`, and hopping terms that are translations by `w_k` with constant
coefficients of any phase. For every subgroup `W` that contains the `w_k`, the states supported in
`W`, a sector of `H`, have the least energy of `H`. -/
theorem groundEnergy_subgroup {J : Type*} [Fintype J] (𝓗 : HopData A K) {w : K → A} {c : K → ℂ}
    (hperm : ∀ k a, 𝓗.perm k a = a + w k) (hcoeff : ∀ k a, 𝓗.coeff k a = c k) {c₀ : ℝ} {α : J → ℝ}
    (hα : ∀ j, 0 ≤ α j) {χ : J → AddChar A ℂ}
    (hdiag : ∀ a, 𝓗.diag a = c₀ - ∑ j, α j * (χ j a).re) (W : AddSubgroup A)
    (hW : ∀ k, w k ∈ W) :
    groundEnergy 𝓗.diag (hoppingPart 𝓗) W = groundEnergy 𝓗.diag (hoppingPart 𝓗) Set.univ := by
  have h := groundEnergy_trivialSector 𝓗 hperm hcoeff hα hdiag
    { carrier := {ζ : AddChar A ℂ | ∀ a ∈ W, ζ a = 1}
      zero_mem' := fun a _ ↦ AddChar.zero_apply a
      add_mem' := fun {ζ ζ'} h h' a ha ↦ by rw [AddChar.add_apply, h a ha, h' a ha, one_mul]
      neg_mem' := fun {ζ} h a ha ↦ by rw [AddChar.neg_apply, h _ (W.neg_mem ha)] }
    fun ζ hζ k ↦ hζ _ (hW k)
  rw [← h]
  congr 1
  refine Set.Subset.antisymm (fun a ha ζ hζ ↦ hζ a ha) fun a ha ↦ ?_
  by_contra haW
  obtain ⟨ζ, hζ⟩ := AddChar.exists_apply_ne_zero.2 (show (QuotientAddGroup.mk a : A ⧸ W) ≠ 0 from
    fun h0 ↦ haW ((QuotientAddGroup.eq_zero_iff a).1 h0))
  refine hζ (ha (ζ.compAddMonoidHom (QuotientAddGroup.mk' W)) fun b hb ↦ ?_)
  change ζ (QuotientAddGroup.mk b) = 1
  rw [(QuotientAddGroup.eq_zero_iff b).2 hb, AddChar.map_zero_eq_one]

end FluxTail

end LGT
