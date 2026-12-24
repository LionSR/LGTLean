/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Resonance
import LGTLean.Net.ProductFormula.LocalUnbounded

/-!
# A resonance between an evolution and a repeated rotation

Let two configurations `i` and `j` with the energies `ω_i` and `ω_j` be coupled by the amplitude
`δ > 0`, and let a diagonal unitary operator `R` with the phases `e^{iα_i}`, `e^{iα_j}` follow every
step `e^{-iτH}` of the evolution. One expects that the rotation averages the coupling to zero if
`α_i ≠ α_j` and `τ` is small. This is not so if the energy difference is large: there are a time
step
```
τ < π / Ω,  Ω = √(δ² + (ω_j - ω_i)² / 4),
```
and a number `k` of steps with `k τ ≤ π² / (4 δ |sin θ|) + τ`, `θ = (α_j - α_i) / 2`, after which
the amplitude of the configuration `j` in the state `(R e^{-iτH})^k b_i` is at least `1 / √2`
(`ManyBody.IsGeneratedBy.exists_kicked_resonance`). As `ω_j - ω_i` grows, the time step tends to
zero and the time `k τ` stays bounded.

*Proof.* Up to a phase the step has on the span of `b_i` and `b_j` the matrix elements
`e^{∓iθ} (cos x ± i (Δ / 2Ω) sin x)` on the diagonal, `x = Ω τ`, `Δ = ω_j - ω_i`. For some `x`
between `0` and `π` they agree, and then the step is a rotation in this plane by an angle `β` with
`sin β = (δ / Ω) sin x`, and `sin x ≥ |sin θ|`.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

/-- For `0 < σ ≤ 1` there is a multiple `k β` of an angle `β` with `sin β = σ` with
`|sin (k β)| ≥ 1 / √2` and `k ≤ π / (4 σ) + 1`, for either sign of `cos β = d`. -/
theorem exists_abs_im_pow_ge {d σ : ℝ} (h : d ^ 2 + σ ^ 2 = 1) (hσ : 0 < σ) :
    ∃ k : ℕ, (k : ℝ) ≤ Real.pi / (4 * σ) + 1 ∧
      √2 / 2 ≤ |(((d : ℂ) + σ * Complex.I) ^ k).im| := by
  have hσ1 : σ ≤ 1 := by nlinarith [sq_nonneg d]
  set β := Real.arcsin σ with hβ
  have hsin : Real.sin β = σ := Real.sin_arcsin (by linarith) hσ1
  have hβ0 : 0 < β := Real.arcsin_pos.2 hσ
  have hβ1 : β ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two σ
  have hσβ : σ ≤ β := by rw [← hsin]; exact Real.sin_le hβ0.le
  have hcos : 0 ≤ Real.cos β := Real.cos_arcsin_nonneg σ
  have hd : d = Real.cos β ∨ d = -Real.cos β := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    have := Real.sin_sq_add_cos_sq β
    rw [hsin] at this
    linarith
  -- the powers
  have hpow : ∀ k : ℕ, |(((d : ℂ) + σ * Complex.I) ^ k).im| = |Real.sin (k * β)| := fun k ↦ by
    have h1 : ((Real.cos β : ℂ) + σ * Complex.I) ^ k = Complex.exp ((k * β : ℝ) * Complex.I) := by
      rw [← hsin, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
        ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    rcases hd with hd | hd
    · rw [hd, h1, Complex.exp_ofReal_mul_I_im]
    · have h2 : ((d : ℂ) + σ * Complex.I) =
          -(starRingEnd ℂ) ((Real.cos β : ℂ) + σ * Complex.I) := by
        rw [hd, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
        push_cast
        ring
      rw [h2, neg_pow, ← map_pow, h1]
      rcases neg_one_pow_eq_or ℂ k with h3 | h3
      · rw [h3, one_mul, Complex.conj_im, abs_neg, Complex.exp_ofReal_mul_I_im]
      · rw [h3, neg_one_mul, Complex.neg_im, abs_neg, Complex.conj_im, abs_neg,
          Complex.exp_ofReal_mul_I_im]
  have hπ := Real.pi_pos
  refine ⟨⌈Real.pi / (4 * β)⌉₊, ?_, ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    gcongr
  · rw [hpow]
    set k := ⌈Real.pi / (4 * β)⌉₊ with hk
    have h1 : Real.pi / 4 ≤ k * β := by
      have := Nat.le_ceil (Real.pi / (4 * β))
      rw [← hk, div_le_iff₀ (by positivity)] at this
      linarith
    have h2 : k * β ≤ 3 * (Real.pi / 4) := by
      by_cases h3 : Real.pi / 4 ≤ β
      · have h4 : k ≤ 1 := by
          rw [hk, Nat.ceil_le, Nat.cast_one, div_le_one (by positivity)]
          linarith
        have h5 : (k : ℝ) ≤ 1 := by exact_mod_cast h4
        nlinarith
      · have := Nat.ceil_lt_add_one (show 0 ≤ Real.pi / (4 * β) by positivity)
        rw [← hk] at this
        have h4 : (Real.pi / (4 * β) + 1) * β = Real.pi / 4 + β := by field_simp
        push Not at h3
        nlinarith
    rw [← Real.sin_pi_div_four]
    refine le_trans ?_ (le_abs_self _)
    rcases le_total (k * β) (Real.pi / 2) with h3 | h3
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h3 h1
    · rw [← Real.sin_pi_sub (k * β)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {U : UnitaryFlow ℓ²(κ, ℂ)} {H : Module.End ℂ M}

/-- **The evolution of two coupled configurations** with the energies `ω̄ - s` and `ω̄ + s`. -/
theorem IsGeneratedBy.apply_of_coupled (hU : IsGeneratedBy b U H) {i j : κ} {ω s δ Ω : ℝ}
    (hΩ : Ω ^ 2 = δ ^ 2 + s ^ 2) (hΩ0 : Ω ≠ 0) (hδ : δ ≠ 0)
    (hi : H (b i) = ((ω - s : ℝ) : ℂ) • b i + (δ : ℂ) • b j)
    (hj : H (b j) = ((ω + s : ℝ) : ℂ) • b j + (δ : ℂ) • b i) (t : ℝ) :
    U t (toL2 b (b i)) = Complex.exp (-(t * ω : ℝ) * Complex.I) •
      ((Real.cos (Ω * t) + s / Ω * Real.sin (Ω * t) * Complex.I : ℂ) • toL2 b (b i) -
        (δ / Ω * Real.sin (Ω * t) * Complex.I : ℂ) • toL2 b (b j)) := by
  have hΩ' : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ0
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  have hΩ2 : (Ω : ℂ) ^ 2 = δ ^ 2 + s ^ 2 := by exact_mod_cast hΩ
  have h1 := hU.apply_of_eigenvector (v := (δ : ℂ) • b i + ((s + Ω : ℝ) : ℂ) • b j) (ε := ω + Ω)
    (by
      rw [map_add, map_smul, map_smul, hi, hj]
      push_cast
      match_scalars <;> first | ring1 | linear_combination -hΩ2) t
  have h2 := hU.apply_of_eigenvector (v := (δ : ℂ) • b i + ((s - Ω : ℝ) : ℂ) • b j) (ε := ω - Ω)
    (by
      rw [map_add, map_smul, map_smul, hi, hj]
      push_cast
      match_scalars <;> first | ring1 | linear_combination -hΩ2) t
  have h3 : toL2 b (b i) = (((Ω - s) / (2 * Ω * δ) : ℝ) : ℂ) •
        toL2 b ((δ : ℂ) • b i + ((s + Ω : ℝ) : ℂ) • b j) +
      (((Ω + s) / (2 * Ω * δ) : ℝ) : ℂ) •
        toL2 b ((δ : ℂ) • b i + ((s - Ω : ℝ) : ℂ) • b j) := by
    simp only [map_add, map_smul]
    push_cast
    match_scalars <;> field_simp <;> ring
  have hexp : ∀ r : ℝ, Complex.exp (-(t * (ω + r) : ℝ) * Complex.I) =
      Complex.exp (-(t * ω : ℝ) * Complex.I) *
        (Real.cos (r * t) - Real.sin (r * t) * Complex.I) := fun r ↦ by
    have h5 : (Real.cos (r * t) - Real.sin (r * t) * Complex.I : ℂ) =
        Complex.exp (-(r * t : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    rw [h5, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h4 := hexp Ω
  have h5 : Complex.exp (-(t * (ω - Ω) : ℝ) * Complex.I) = Complex.exp (-(t * ω : ℝ) * Complex.I) *
      (Real.cos (Ω * t) + Real.sin (Ω * t) * Complex.I) := by
    have h6 := hexp (-Ω)
    rw [show -Ω * t = -(Ω * t) by ring, Real.cos_neg, Real.sin_neg, ← sub_eq_add_neg] at h6
    rw [h6, Complex.ofReal_neg]
    ring
  conv_lhs => rw [h3]
  rw [map_add, map_smul, map_smul, h1, h2, h4, h5]
  simp only [map_add, map_smul]
  push_cast
  match_scalars
  · field_simp
    ring
  · field_simp
    linear_combination (-2 * Complex.I * Complex.sin (Ω * t)) * hΩ2

/-- **A resonance between an evolution and a repeated rotation.** Let the configurations `i ≠ j`
with the energies `ω - s` and `ω + s` be coupled by the amplitude `δ > 0`, and let the operator `R`
multiply them by the phases `e^{i(α - θ)}` and `e^{i(α + θ)}`, `sin θ ≠ 0`. There are a time step
`0 < τ < π / √(δ² + s²)` and a number `k` of steps with `k τ ≤ π² / (4 δ |sin θ|) + τ` such that
the amplitude of `j` in the state `(R U(τ))^k b_i` is at least `√2 / 2`. -/
theorem IsGeneratedBy.exists_kicked_resonance (hU : IsGeneratedBy b U H) {i j : κ} (hij : i ≠ j)
    {ω s δ : ℝ} (hδ : 0 < δ) (hi : H (b i) = ((ω - s : ℝ) : ℂ) • b i + (δ : ℂ) • b j)
    (hj : H (b j) = ((ω + s : ℝ) : ℂ) • b j + (δ : ℂ) • b i) {R : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    {α θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (hRi : R (toL2 b (b i)) = Complex.exp ((α - θ : ℝ) * Complex.I) • toL2 b (b i))
    (hRj : R (toL2 b (b j)) = Complex.exp ((α + θ : ℝ) * Complex.I) • toL2 b (b j)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < Real.pi / √(δ ^ 2 + s ^ 2) ∧
      ∃ k : ℕ, k * τ ≤ Real.pi ^ 2 / (4 * δ * |Real.sin θ|) + τ ∧
        √2 / 2 ≤ ‖((R * U.toCLM τ) ^ k) (toL2 b (b i)) j‖ := by
  classical
  have hπ := Real.pi_pos
  set Ω := √(δ ^ 2 + s ^ 2) with hΩdef
  have hΩ : Ω ^ 2 = δ ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hΩ0 : 0 < Ω := Real.sqrt_pos.2 (by positivity)
  -- the time step at which the diagonal elements agree
  obtain ⟨x, hx0, hxπ, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < Real.pi ∧
      s / Ω * Real.sin x * Real.cos θ - Real.cos x * Real.sin θ = 0 := by
    set h : ℝ → ℝ := fun x ↦ s / Ω * Real.sin x * Real.cos θ - Real.cos x * Real.sin θ with hh
    have hc : ContinuousOn h (Set.uIcc 0 Real.pi) := by
      rw [hh]
      fun_prop
    have h0 : h 0 = -Real.sin θ := by simp [hh]
    have h1 : h Real.pi = Real.sin θ := by simp [hh]
    have h2 : (0 : ℝ) ∈ Set.uIcc (h 0) (h Real.pi) := by
      rw [h0, h1, Set.mem_uIcc]
      rcases le_total 0 (Real.sin θ) with h | h
      · exact .inl ⟨by linarith, h⟩
      · exact .inr ⟨h, by linarith⟩
    obtain ⟨x, hx, hx'⟩ := intermediate_value_uIcc hc h2
    rw [Set.uIcc_of_le hπ.le] at hx
    refine ⟨x, hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_, hx'⟩
    · rintro rfl
      rw [h0] at hx'
      exact hθ (by linarith)
    · rintro rfl
      exact hθ (h1.symm.trans hx')
  have hsinx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  set z := s / Ω * Real.sin x with hz
  set σ := δ / Ω * Real.sin x with hσdef
  set d := Real.cos x * Real.cos θ + z * Real.sin θ with hd
  have hσ : 0 < σ := by positivity
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_add_cos_sq θ
  have hzσ : z ^ 2 + σ ^ 2 = Real.sin x ^ 2 := by
    rw [hz, hσdef]
    field_simp
    linear_combination -hΩ
  have hdσ : d ^ 2 + σ ^ 2 = 1 := by
    have h3 : d ^ 2 = Real.cos x ^ 2 + z ^ 2 := by
      have h4 : d ^ 2 + (z * Real.cos θ - Real.cos x * Real.sin θ) ^ 2 =
          (Real.cos x ^ 2 + z ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
        rw [hd]
        ring
      rw [hx, h2] at h4
      linarith
    linarith
  have hsin : |Real.sin θ| ≤ Real.sin x := by
    refine abs_le_of_sq_le_sq ?_ hsinx.le
    have h3 : z ^ 2 ≤ Real.sin x ^ 2 := by nlinarith [sq_nonneg σ]
    have h4 : (z * Real.cos θ) ^ 2 = (Real.cos x * Real.sin θ) ^ 2 := by
      rw [sub_eq_zero.1 hx]
    have h5 : z ^ 2 * Real.cos θ ^ 2 ≤ Real.sin x ^ 2 * Real.cos θ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    nlinarith
  -- the step
  set τ := x / Ω with hτ
  have hΩτ : Ω * τ = x := by rw [hτ]; field_simp
  have hUi := hU.apply_of_coupled hΩ hΩ0.ne' hδ.ne' hi hj τ
  have hUj := hU.apply_of_coupled (i := j) (j := i) (ω := ω) (s := -s) (δ := δ) (Ω := Ω)
    (by rw [neg_sq, hΩ]) hΩ0.ne' hδ.ne' (by rw [sub_neg_eq_add]; exact hj)
    (by rw [← sub_eq_add_neg]; exact hi) τ
  rw [hΩτ] at hUi hUj
  set e₁ := toL2 b (b i) with he₁
  set e₂ := toL2 b (b j) with he₂
  set p := Complex.exp (-(τ * ω : ℝ) * Complex.I) * Complex.exp (α * Complex.I) with hp
  set u := Complex.exp (θ * Complex.I) with hu
  have hu' : Complex.exp (-(θ : ℂ) * Complex.I) * u = 1 := by
    rw [hu, ← Complex.exp_add]
    simp
  have hue : u = Real.cos θ + Real.sin θ * Complex.I := by
    rw [hu, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hue' : Complex.exp (-(θ : ℂ) * Complex.I) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  have hexp1 : Complex.exp ((α - θ : ℝ) * Complex.I) = Complex.exp (α * Complex.I) *
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp2 : Complex.exp ((α + θ : ℝ) * Complex.I) = Complex.exp (α * Complex.I) * u := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hxC : (z : ℂ) * Real.cos θ - Real.cos x * Real.sin θ = 0 := by exact_mod_cast hx
  have hdC : (d : ℂ) = Real.cos x * Real.cos θ + z * Real.sin θ := by rw [hd]; push_cast; rfl
  have hzC : (z : ℂ) = s / Ω * Real.sin x := by rw [hz]; push_cast; rfl
  have hσC : (σ : ℂ) = δ / Ω * Real.sin x := by rw [hσdef]; push_cast; rfl
  have hI := Complex.I_sq
  have hd1 : Complex.exp (-(θ : ℂ) * Complex.I) * (Real.cos x + z * Complex.I) = d := by
    rw [hue', hdC]
    linear_combination Complex.I * hxC - (Real.sin θ : ℂ) * z * hI
  have hd2 : u * (Real.cos x - z * Complex.I) = d := by
    rw [hue, hdC]
    linear_combination -Complex.I * hxC - (Real.sin θ : ℂ) * z * hI
  set S := R * U.toCLM τ with hS
  have hS1 : S e₁ = p • ((d : ℂ) • e₁ - (σ * Complex.I * u) • e₂) := by
    change R (U τ e₁) = _
    rw [hUi, map_smul, map_sub, map_smul, map_smul, hRi, hRj, hexp1, hexp2, ← hzC, ← hσC, ← hd1, hp]
    match_scalars <;> ring
  have hS2 : S e₂ = p • ((d : ℂ) • e₂ -
      (σ * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I)) • e₁) := by
    change R (U τ e₂) = _
    rw [hUj, map_smul, map_sub, map_smul, map_smul, hRi, hRj, hexp1, hexp2, ← hσC, ← hd2]
    push_cast
    rw [show (-(s : ℂ) / Ω * Complex.sin x) = -z by rw [hzC, Complex.ofReal_sin]; ring, hp]
    match_scalars <;> ring
  -- the eigenvectors of the step
  have hw1 : S (e₁ + u • e₂) = (p * (d - σ * Complex.I)) • (e₁ + u • e₂) := by
    rw [map_add, map_smul, hS1, hS2]
    match_scalars
    · linear_combination (-(p * σ * Complex.I)) * hu'
    · ring
  have hw2 : S (e₁ - u • e₂) = (p * (d + σ * Complex.I)) • (e₁ - u • e₂) := by
    rw [map_sub, map_smul, hS1, hS2]
    match_scalars
    · linear_combination (p * σ * Complex.I) * hu'
    · ring
  have hpow : ∀ (v : ℓ²(κ, ℂ)) (a : ℂ), S v = a • v → ∀ k : ℕ, (S ^ k) v = a ^ k • v :=
    fun v a hv k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ']
  obtain ⟨k, hk1, hk2⟩ := exists_abs_im_pow_ge hdσ hσ
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ, hτ0, by rw [hτ]; gcongr, k, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hk1 hτ0.le).trans ?_
    rw [add_mul, one_mul]
    gcongr
    have h3 : Real.pi / (4 * σ) * τ = Real.pi * x / (4 * δ * Real.sin x) := by
      rw [hσdef, hτ]
      field_simp
    rw [h3, sq]
    have := abs_pos.2 hθ
    gcongr
  · have h3 : e₁ = (1 / 2 : ℂ) • (e₁ + u • e₂) + (1 / 2 : ℂ) • (e₁ - u • e₂) := by module
    have h4 : (S ^ k) e₁ = (1 / 2 : ℂ) • (p * (d - σ * Complex.I)) ^ k • (e₁ + u • e₂) +
        (1 / 2 : ℂ) • (p * (d + σ * Complex.I)) ^ k • (e₁ - u • e₂) := by
      conv_lhs => rw [h3]
      rw [map_add, map_smul, map_smul, hpow _ _ hw1, hpow _ _ hw2]
    have h5 : e₁ j = 0 := by
      rw [he₁, toL2_apply, b.repr_self, Finsupp.single_eq_of_ne' hij]
    have h6 : e₂ j = 1 := by rw [he₂, toL2_apply, b.repr_self, Finsupp.single_eq_same]
    have h7 : (S ^ k) e₁ j = p ^ k * u * (-(((d + σ * Complex.I) ^ k).im : ℂ) * Complex.I) := by
      have h8 : ((d : ℂ) - σ * Complex.I) ^ k = (starRingEnd ℂ) ((d + σ * Complex.I) ^ k) := by
        rw [map_pow, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
        ring
      have h9 := Complex.sub_conj ((d + σ * Complex.I : ℂ) ^ k)
      rw [h4]
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, h5, h6, smul_eq_mul, mul_pow, h8]
      push_cast at h9
      linear_combination (-(1 / 2) * p ^ k * u) * h9
    have hpn : ‖p‖ = 1 := by
      rw [hp, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h7, norm_mul, norm_mul, norm_pow, hpn, one_pow, one_mul, hu, Complex.norm_exp_ofReal_mul_I,
      one_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hk2

end ManyBody

end
