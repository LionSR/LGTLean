/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDBackground
import LGTLean.Reduction.TiltedState

/-!
# The electric flux in the physical ground state of compact QED

Let `ψ` be a normalized ground state of compact QED on a finite lattice, for example the state
without static charges, and `e` a link that lies in at most `n` plaquettes, each passing it at most
once. For every real `s`

`⟨e^{2 s l_e}⟩ ≤ exp((8 √n / g²) (cosh(s/2) - 1))`,

so that `⟨l_e²⟩ ≤ √n / (2 g²)` and, for `g² m ≥ √n`,

`P(l_e ≥ m) ≤ (e √n / (g² m))^{4m}`

(`LGT.CompactQED.tsum_exp_flux_le`, `LGT.CompactQED.tsum_sq_flux_le`,
`LGT.CompactQED.tsum_groundState_flux_tail_le`). **The bounds do not depend on the lattice outside
the plaquettes of the link**, need no gap and no uniqueness of the ground state, and hold at every
coupling. An eigenstate with the energy `E₀ + ω` satisfies the first bound with the additional
factor `e^{2 √(2ω) |s| / g}`.

The argument of `LGTLean/Reduction/EnergyDensity.lean` for the flux of a link sets the link to zero.
This violates Gauss' law, and the bounds obtained in this way hold for the least energy over all
static charges; they do not exclude that a state without charges avoids small fluxes at a link. Here
Gauss' law plays no role: by `LGT.CompactQED.sum_meanFlux_sq_le` a mean flux `m` of the link costs
at least the energy `g² m²/2`, for all states, and tilting the ground state by `e^{s l_e}` costs at
most `(n/g²) (cosh s - 1)`, because only the plaquettes of the link change `l_e`
(`LGTLean/Reduction/TiltedState.lean`).

The bound of `⟨l_e²⟩` is of the right order at weak coupling. In the harmonic approximation, free
photons on the same lattice, `⟨l_e²⟩ = (1/2g²) (√(ᵗw w))_{ee}` with the matrix `w_{pe}` of the flows
of the plaquettes, and `(√(ᵗw w))_{ee} ≤ √((ᵗw w)_{ee}) = √n`. This comparison is not part of the
formal statements.

More generally the bounds hold for `Σ_e b_e l_e`, `b` real, with `n` replaced by
`Σ_e b_e² · Σ_p (Σ_e b_e w_{pe})²`, provided `|Σ_e b_e w_{pe}| ≤ 1` for all plaquettes: for the
electric flux through a surface the second factor only counts the plaquettes at its boundary
(`LGT.CompactQED.tsum_exp_linear_le`).

The Hamiltonian is that of arXiv:1503.02312, `eq:abKS` (line 726); the bounds are the library's own.

## Main results

* `LGT.CompactQED.tsum_exp_linear_le` — exponential moments of a linear function of the fluxes.
* `LGT.CompactQED.tsum_exp_flux_le`, `LGT.CompactQED.tsum_sq_flux_le`,
  `LGT.CompactQED.tsum_groundState_flux_tail_le` — **the flux of a link in the ground state,
  uniformly in the volume**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open Finset FluxTail Real Filter Topology

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- An eigenvector of the Hamiltonian has a square-summable electric energy. -/
theorem memℓp_sum_sq_mul_of_act_eq (hg : g ≠ 0) {ψ : ℓ²(E → ℤ, ℂ)} {ε : ℝ}
    (hE : ∀ l, (hopData Λ plaq g).act ψ l = ε * ψ l) :
    Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * ψ l) 2 := by
  have hact : Memℓp ((hopData Λ plaq g).act ψ) 2 := by
    rw [show (hopData Λ plaq g).act ψ = fun l ↦ (ε : ℂ) * ψ l from funext hE]
    exact (lp.memℓp ψ).const_mul _
  have h := (memℓp_diag_mul (hopData Λ plaq g) (lp.memℓp ψ) hact).const_mul
    ((2 / g ^ 2 : ℝ) : ℂ)
  convert h using 1
  funext l
  change _ = ((2 / g ^ 2 : ℝ) : ℂ) * (((g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * ψ l)
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

omit [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq E] in
/-- The mean of a linear function of the fluxes. -/
theorem hasSum_linear_mul_norm_sq (b : E → ℝ) {y : ℓ²(E → ℤ, ℂ)}
    (hy : Summable fun l ↦ (∑ e, (l e : ℝ) ^ 2) * ‖y l‖ ^ 2) :
    HasSum (fun l : E → ℤ ↦ (∑ e, b e * l e) * ‖y l‖ ^ 2) (∑ e, b e * meanFlux y e) := by
  have h := hasSum_sum (s := univ) fun e _ ↦
    ((summable_flux_mul_norm_sq hy e).hasSum.mul_left (b e))
  refine h.congr_fun fun l ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun e _ ↦ by ring

/-- **Exponential moments of a linear function of the electric fluxes.** Let `b` be real
coefficients with `|Σ_e b_e w_{pe}| ≤ 1` for the flows `w_p` of all plaquettes, `Σ_e b_e² ≤ β` and
`Σ_p (Σ_e b_e w_{pe})² ≤ ν`. For an eigenstate `ψ` of compact QED with the energy `E₀ + ω`, `E₀` the
ground state energy, and `s ≥ 0`

`Σ_l e^{2s Σ_e b_e l_e} |ψ(l)|² ≤ exp(2 √(2βω/g²) s + (8 √(βν)/g²) (cosh(s/2) - 1)) ‖ψ‖²`. -/
theorem tsum_exp_linear_le (hg : g ≠ 0) {ψ : ℓ²(E → ℤ, ℂ)} {ω : ℝ} (hω : 0 ≤ ω)
    (hE : ∀ l, (hopData Λ plaq g).act ψ l =
      (((hopData Λ plaq g).groundEnergy Set.univ + ω : ℝ) : ℂ) * ψ l) {b : E → ℝ} {β ν : ℝ}
    (hb : ∑ e, b e ^ 2 ≤ β) (hw : ∀ p, |∑ e, b e * (plaq p).2.flow e| ≤ 1)
    (hν : ∑ p, (∑ e, b e * (plaq p).2.flow e) ^ 2 ≤ ν) {s : ℝ} (hs : 0 ≤ s) :
    (Summable fun l : E → ℤ ↦ Real.exp (2 * s * ∑ e, b e * l e) * ‖ψ l‖ ^ 2) ∧
      ∑' l : E → ℤ, Real.exp (2 * s * ∑ e, b e * l e) * ‖ψ l‖ ^ 2 ≤
        Real.exp (2 * √(2 * β * ω / g ^ 2) * s +
          8 * √(β * ν) / g ^ 2 * (Real.cosh (s / 2) - 1)) * ‖ψ‖ ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hβ : 0 ≤ β := (sum_nonneg fun e _ ↦ sq_nonneg (b e)).trans hb
  have hν0 : 0 ≤ ν := (sum_nonneg fun p _ ↦ sq_nonneg (∑ e, b e * (plaq p).2.flow e)).trans hν
  have hψ := memℓp_sum_sq_mul_of_act_eq hg hE
  have h := tsum_exp_mul_le (hopData Λ plaq g) (E₀ := (hopData Λ plaq g).groundEnergy Set.univ)
    (Φ := fun l : E → ℤ ↦ ∑ e, b e * l e) (κ := 2 * β / g ^ 2)
    (w := fun p ↦ |∑ e, b e * (plaq p).2.flow e|) (v := (g ^ 2)⁻¹ / 2 * ν) hE
    (le_add_of_nonneg_right hω) (hasSum_linear_mul_norm_sq b
      (summable_sum_sq_mul_norm_sq hψ)).summable (by positivity) (fun y hy _ ↦ ?_)
    (fun p l ↦ ?_) (fun p ↦ by rw [abs_abs]; exact hw p) (fun p ↦ by
      change 0 ≤ (g ^ 2)⁻¹ / 2
      positivity) ?_ hs
  · have h1 : 2 * β / g ^ 2 * ((g ^ 2)⁻¹ / 2 * ν) = β * ν / (g ^ 2) ^ 2 := by
      field_simp
    have h2 : 8 * √(β * ν / (g ^ 2) ^ 2) = 8 * √(β * ν) / g ^ 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hg2.le, mul_div_assoc]
    rwa [add_sub_cancel_left, h1, h2, div_mul_eq_mul_div] at h
  · -- the mean value
    have hy' : Memℓp (fun l ↦ ((∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l) 2 := by
      have h2 := hy.const_mul ((2 / g ^ 2 : ℝ) : ℂ)
      convert h2 using 1
      funext l
      change _ = ((2 / g ^ 2 : ℝ) : ℂ) * (((g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * y l)
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      field_simp
    rw [(hasSum_linear_mul_norm_sq b (summable_sum_sq_mul_norm_sq hy')).tsum_eq]
    have h1 := sum_meanFlux_sq_le (Λ := Λ) (plaq := plaq) hg hy'
    calc (∑ e, b e * meanFlux y e) ^ 2 ≤ (∑ e, b e ^ 2) * ∑ e, meanFlux y e ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ β * ∑ e, meanFlux y e ^ 2 := by gcongr
      _ = 2 * β / g ^ 2 * (g ^ 2 / 2 * ∑ e, meanFlux y e ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  · -- one plaquette
    refine le_of_eq ?_
    change |∑ e, b e * ((l e : ℤ) : ℝ) - ∑ e, b e * (((l + (plaq p).2.flow) e : ℤ) : ℝ)| = _
    rw [← sum_sub_distrib, ← abs_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Pi.add_apply, Int.cast_add]
    ring
  · change ∑ p, (g ^ 2)⁻¹ / 2 * |∑ e, b e * (plaq p).2.flow e| ^ 2 ≤ _
    simp_rw [sq_abs]
    rw [← mul_sum]
    gcongr

variable {n : ℕ}

/-- **Exponential moments of the electric flux of a link, uniformly in the volume.** Let `ψ` be an
eigenstate of compact QED with the energy `E₀ + ω`, `E₀` the ground state energy, and let the link
`e` lie in at most `n` plaquettes, each passing it at most once. For every real `s`

`Σ_l e^{2 s l_e} |ψ(l)|² ≤ exp(2 √(2ω/g²) |s| + (8 √n/g²) (cosh(s/2) - 1)) ‖ψ‖²`. -/
theorem tsum_exp_flux_le (hg : g ≠ 0) {ψ : ℓ²(E → ℤ, ℂ)} {ω : ℝ} (hω : 0 ≤ ω)
    (hE : ∀ l, (hopData Λ plaq g).act ψ l =
      (((hopData Λ plaq g).groundEnergy Set.univ + ω : ℝ) : ℂ) * ψ l) {e : E}
    (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1)
    (hn : (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (s : ℝ) :
    (Summable fun l : E → ℤ ↦ Real.exp (2 * s * l e) * ‖ψ l‖ ^ 2) ∧
      ∑' l : E → ℤ, Real.exp (2 * s * l e) * ‖ψ l‖ ^ 2 ≤
        Real.exp (2 * √(2 * ω / g ^ 2) * |s| +
          8 * √n / g ^ 2 * (Real.cosh (s / 2) - 1)) * ‖ψ‖ ^ 2 := by
  -- the case of both signs
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ t : ℝ, 0 ≤ t →
      (Summable fun l : E → ℤ ↦ Real.exp (2 * t * (σ * l e)) * ‖ψ l‖ ^ 2) ∧
        ∑' l : E → ℤ, Real.exp (2 * t * (σ * l e)) * ‖ψ l‖ ^ 2 ≤
          Real.exp (2 * √(2 * ω / g ^ 2) * t +
            8 * √n / g ^ 2 * (Real.cosh (t / 2) - 1)) * ‖ψ‖ ^ 2 := fun σ hσ t ht ↦ by
    have h1 : ∀ l : E → ℤ, ∑ e', (Pi.single e σ : E → ℝ) e' * (l e' : ℝ) = σ * l e := fun l ↦ by
      rw [sum_eq_single e (fun e' _ he ↦ by rw [Pi.single_eq_of_ne he, zero_mul]) (by simp),
        Pi.single_eq_same]
    have hσ1 : |σ| = 1 := by
      rw [← sqrt_sq_eq_abs, hσ, sqrt_one]
    have h2 := tsum_exp_linear_le (b := Pi.single e σ) (β := 1) (ν := n) hg hω hE (by
        rw [sum_eq_single e (fun e' _ he ↦ by rw [Pi.single_eq_of_ne he]; simp) (by simp),
          Pi.single_eq_same, hσ]) (fun p ↦ by
        rw [h1, abs_mul, hσ1, one_mul]
        exact_mod_cast hflow p) (by
        simp_rw [h1, mul_pow, hσ, one_mul]
        calc ∑ p, ((plaq p).2.flow e : ℝ) ^ 2
            ≤ ∑ p, if (plaq p).2.flow e ≠ 0 then (1 : ℝ) else 0 := sum_le_sum fun p _ ↦ by
              split_ifs with h
              · rw [← sq_abs]
                have h3 : |((plaq p).2.flow e : ℝ)| ≤ 1 := by exact_mod_cast hflow p
                exact pow_le_one₀ (abs_nonneg _) h3
              · rw [not_not.1 h]
                simp
          _ = ((univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) := by
              rw [sum_boole]
          _ ≤ n := by exact_mod_cast hn) ht
    simpa only [h1, mul_one, one_mul] using h2
  rcases le_total 0 s with hs | hs
  · have h := key 1 (one_pow 2) s hs
    simpa only [one_mul, abs_of_nonneg hs] using h
  · have h := key (-1) (by norm_num) (-s) (neg_nonneg.2 hs)
    have h1 : ∀ l : E → ℤ, 2 * -s * (-1 * (l e : ℝ)) = 2 * s * l e := fun l ↦ by ring
    simp only [h1, neg_div, Real.cosh_neg] at h
    rwa [abs_of_nonpos hs]

/-- **The mean square of the electric flux of a link in the ground state is at most `√n / (2g²)`**,
uniformly in the volume: `ψ` a ground state of compact QED, `e` a link in at most `n` plaquettes,
each passing it at most once. -/
theorem tsum_sq_flux_le (hg : g ≠ 0) {ψ : ℓ²(E → ℤ, ℂ)}
    (hE : ∀ l, (hopData Λ plaq g).act ψ l = ((hopData Λ plaq g).groundEnergy Set.univ : ℂ) * ψ l)
    {e : E} (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1)
    (hn : (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) :
    ∑' l : E → ℤ, (l e : ℝ) ^ 2 * ‖ψ l‖ ^ 2 ≤ √n / (2 * g ^ 2) * ‖ψ‖ ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  set C : ℝ := 8 * √n / g ^ 2 with hC
  have hE' : ∀ l, (hopData Λ plaq g).act ψ l =
      (((hopData Λ plaq g).groundEnergy Set.univ + 0 : ℝ) : ℂ) * ψ l := by simpa using hE
  have hsq : Summable fun l : E → ℤ ↦ (l e : ℝ) ^ 2 * ‖ψ l‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
      (summable_sum_sq_mul_norm_sq (memℓp_sum_sq_mul_of_act_eq hg hE))
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun e ↦ (l e : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ e)) (by positivity)
  set S := ∑' l : E → ℤ, (l e : ℝ) ^ 2 * ‖ψ l‖ ^ 2 with hS
  -- the bound at finite `s`
  have h1 : ∀ s : ℝ, 0 < s →
      2 * S * s ^ 2 ≤ (Real.exp (C * (Real.cosh (s / 2) - 1)) - 1) * ‖ψ‖ ^ 2 := fun s hs ↦ by
    have h2 := tsum_exp_flux_le hg le_rfl hE' hflow hn s
    have h3 := tsum_exp_flux_le hg le_rfl hE' hflow hn (-s)
    simp only [mul_zero, zero_div, sqrt_zero, zero_mul, zero_add, neg_div, Real.cosh_neg] at h2 h3
    have h4 : ∀ l : E → ℤ, (2 + 4 * s ^ 2 * (l e : ℝ) ^ 2) * ‖ψ l‖ ^ 2 ≤
        Real.exp (2 * s * l e) * ‖ψ l‖ ^ 2 + Real.exp (2 * -s * l e) * ‖ψ l‖ ^ 2 := fun l ↦ by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h5 := sum_le_hasSum (range 2) (fun i _ ↦ div_nonneg
        (Even.pow_nonneg (even_two_mul i) (2 * s * (l e : ℝ))) (by positivity))
        (Real.hasSum_cosh (2 * s * l e))
      rw [sum_range_succ, sum_range_one] at h5
      norm_num at h5
      rw [Real.cosh_eq] at h5
      rw [show 2 * -s * (l e : ℝ) = -(2 * s * l e) by ring]
      linarith
    have h6 : Summable fun l : E → ℤ ↦ (2 + 4 * s ^ 2 * (l e : ℝ) ^ 2) * ‖ψ l‖ ^ 2 :=
      (((summable_norm_sq ψ).mul_left 2).add (hsq.mul_left (4 * s ^ 2))).congr fun l ↦ by ring
    have h7 : ∑' l : E → ℤ, (2 + 4 * s ^ 2 * (l e : ℝ) ^ 2) * ‖ψ l‖ ^ 2 =
        2 * ‖ψ‖ ^ 2 + 4 * s ^ 2 * S := by
      rw [← tsum_norm_sq, hS, ← tsum_mul_left, ← tsum_mul_left,
        ← ((summable_norm_sq ψ).mul_left 2).tsum_add (hsq.mul_left (4 * s ^ 2))]
      exact tsum_congr fun l ↦ by ring
    have h8 := h6.tsum_le_tsum h4 (h2.1.add h3.1)
    rw [h7, h2.1.tsum_add h3.1] at h8
    linarith [h2.2, h3.2]
  -- the limit `s → 0`, in the variable `r = s²`
  set f : ℝ → ℝ := fun r ↦ Real.exp (C * (Real.exp (r / 8) - 1)) with hf
  have hC0 : 0 ≤ C := by positivity
  have h2 : ∀ r : ℝ, 0 < r → 2 * S ≤ r⁻¹ • (f (0 + r) - f 0) * ‖ψ‖ ^ 2 := fun r hr ↦ by
    have h3 := h1 (√r) (sqrt_pos.2 hr)
    rw [sq_sqrt hr.le] at h3
    have h4 : Real.cosh (√r / 2) ≤ Real.exp (r / 8) := by
      refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
      rw [div_pow, sq_sqrt hr.le]
      congr 1
      ring
    have h5 : f 0 = 1 := by simp [hf]
    rw [smul_eq_mul, zero_add, h5, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hr]
    refine h3.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ 1) (by positivity))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hC0)
  have h9 : HasDerivAt f (C / 8) 0 := by
    have h3 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 8)) (1 / 8) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 8).exp
    have h4 := ((h3.sub_const 1).const_mul C).exp
    simp only [zero_div, Real.exp_zero, sub_self, mul_zero, one_mul] at h4
    rwa [mul_one_div] at h4
  have h10 : 2 * S ≤ C / 8 * ‖ψ‖ ^ 2 :=
    ge_of_tendsto (h9.tendsto_slope_zero_right.mul_const _)
      (eventually_nhdsWithin_of_forall fun r hr ↦ h2 r hr)
  have h11 : C / 8 = 2 * (√n / (2 * g ^ 2)) := by
    rw [hC]
    field_simp
  rw [h11] at h10
  linarith

/-- **The tail of the electric flux of a link in the ground state, uniformly in the volume.** Let
`ψ` be a ground state of compact QED and `e` a link in at most `n` plaquettes, each passing it at
most once. The probability of a flux `|l_e| ≥ m`, `m ≥ √n / g²`, is at most
`2 (e √n / (g² m))^{4m}`. -/
theorem tsum_groundState_flux_tail_le (hg : g ≠ 0) {ψ : ℓ²(E → ℤ, ℂ)}
    (hE : ∀ l, (hopData Λ plaq g).act ψ l = ((hopData Λ plaq g).groundEnergy Set.univ : ℂ) * ψ l)
    {e : E} (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1)
    (hn : (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hn0 : 0 < n) {m : ℕ}
    (hm : √n ≤ g ^ 2 * m) :
    ∑' l : E → ℤ, {l : E → ℤ | (m : ℤ) ≤ |l e|}.indicator (fun l ↦ ‖ψ l‖ ^ 2) l ≤
      2 * (Real.exp 1 * √n / (g ^ 2 * m)) ^ (4 * m) * ‖ψ‖ ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hn1 : 0 < √(n : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 hn0)
  have hm0 : (0 : ℝ) < m := by
    by_contra h
    have h1 : g ^ 2 * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg2.le (not_lt.1 h)
    linarith
  have hE' : ∀ l, (hopData Λ plaq g).act ψ l =
      (((hopData Λ plaq g).groundEnergy Set.univ + 0 : ℝ) : ℂ) * ψ l := by simpa using hE
  -- the choice of `s`
  set R : ℝ := g ^ 2 * m / √n with hR
  have hR1 : 1 ≤ R := (one_le_div hn1).2 hm
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set s : ℝ := 2 * Real.log R with hs
  have hs0 : 0 ≤ s := mul_nonneg zero_le_two (Real.log_nonneg hR1)
  have h2 := tsum_exp_flux_le hg le_rfl hE' hflow hn s
  have h3 := tsum_exp_flux_le hg le_rfl hE' hflow hn (-s)
  simp only [mul_zero, zero_div, sqrt_zero, zero_mul, zero_add, neg_div, Real.cosh_neg] at h2 h3
  -- the value of the bound
  have h4 : Real.exp (-(2 * s * m)) * Real.exp (8 * √n / g ^ 2 * (Real.cosh (s / 2) - 1)) ≤
      (Real.exp 1 * √n / (g ^ 2 * m)) ^ (4 * m) := by
    have h5 : 8 * √n / g ^ 2 * (Real.cosh (s / 2) - 1) ≤ 4 * m := by
      have h6 : Real.cosh (s / 2) - 1 ≤ R / 2 := by
        rw [hs, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_eq, Real.exp_neg,
          Real.exp_log hR0]
        have h7 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
        linarith
      calc _ ≤ 8 * √n / g ^ 2 * (R / 2) := by gcongr
        _ = 4 * m := by
          rw [hR]
          field_simp
          ring
    have h8 : Real.exp 1 * √n / (g ^ 2 * m) = Real.exp (1 - Real.log R) := by
      rw [Real.exp_sub, Real.exp_log hR0, hR]
      field_simp
    rw [h8, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    rw [hs]
    linarith
  -- the indicator
  have h5 : ∀ l : E → ℤ, {l : E → ℤ | (m : ℤ) ≤ |l e|}.indicator (fun l ↦ ‖ψ l‖ ^ 2) l ≤
      Real.exp (-(2 * s * m)) * (Real.exp (2 * s * l e) * ‖ψ l‖ ^ 2 +
        Real.exp (2 * -s * l e) * ‖ψ l‖ ^ 2) := fun l ↦ by
    by_cases hl : (m : ℤ) ≤ |l e|
    · rw [Set.indicator_of_mem (show l ∈ {l : E → ℤ | (m : ℤ) ≤ |l e|} from hl), ← add_mul,
        ← mul_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
      refine le_mul_of_one_le_left (by positivity) ?_
      have h6 : (m : ℝ) ≤ |(l e : ℝ)| := by exact_mod_cast hl
      rcases le_abs.1 h6 with h7 | h7
      · have h8 : 1 ≤ Real.exp (-(2 * s * m) + 2 * s * l e) :=
          Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h7 hs0])
        linarith [Real.exp_pos (-(2 * s * m) + 2 * -s * l e)]
      · have h8 : 1 ≤ Real.exp (-(2 * s * m) + 2 * -s * l e) :=
          Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h7 hs0])
        linarith [Real.exp_pos (-(2 * s * m) + 2 * s * l e)]
    · rw [Set.indicator_of_notMem (show l ∉ {l : E → ℤ | (m : ℤ) ≤ |l e|} from hl)]
      positivity
  have h6 := ((summable_norm_sq ψ).indicator _).tsum_le_tsum h5
    ((h2.1.add h3.1).mul_left (Real.exp (-(2 * s * m))))
  rw [tsum_mul_left, h2.1.tsum_add h3.1] at h6
  refine h6.trans ?_
  calc _ ≤ Real.exp (-(2 * s * m)) * (2 * (Real.exp (8 * √n / g ^ 2 *
        (Real.cosh (s / 2) - 1)) * ‖ψ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [h2.2, h3.2]) (Real.exp_pos _).le
    _ = 2 * (Real.exp (-(2 * s * m)) * Real.exp (8 * √n / g ^ 2 *
        (Real.cosh (s / 2) - 1))) * ‖ψ‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

end CompactQED

end LGT
