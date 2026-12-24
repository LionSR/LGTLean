/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.FluxHopping

/-!
# The error of the product formula, uniformly in the coupling

Notation of `LGTLean/Reduction/UniformTrotter/FluxShift.lean` and
`LGTLean/Reduction/UniformTrotter/FluxHopping.lean`: on `ℓ²(X)`, `X` a set of configurations that
carry integer fluxes, `A = (g²/2) Σ_e x_e²` is unbounded, `B = (1/(2g²)) Σ_p (2 - T_p - T_p†)` has
a norm of order `N/g²`, `M` is a bounded potential and `K` a sum of one hopping term for every
link. At most `n` loops contain a link, a loop has at most `q ≥ 2` links, and `N = |P|`. Let

`S(τ) = e^{-i τ (A + M) / 2} e^{-i τ (B + K)} e^{-i τ (A + M) / 2}`.

Let `κ` bound the hopping amplitudes, `δ` the change of `M` in a hop, and let a hop commute with
all but `D` others. For a combination `u` of eigenvectors of `A + M + B + K` with energies at most
`𝓔` in absolute value, and `n q τ ≤ 1`,

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (rτ) τ² ((nq/2) 𝓜 +
  (κ (nq/2 + max(1, g²) + δ² + κ) + D κ² (1 + δ + κ)) (𝓜 + max(1, g²) |E|/2)) ‖u(0)‖`,

`𝓜 = 𝓔 + ‖M‖ + |E| κ + max(1, g²) qN/2`
(`LGT.UniformTrotter.FluxHopping.norm_strangStep_pow_evolution_sub_le`). Without the potential and
the hopping terms this is `(nq/2) (rτ) τ² (𝓔 + max(1, g²) qN/2) ‖u(0)‖`
(`LGT.UniformTrotter.norm_strangStep_pow_evolution_sub_le`). No power of `1/g` occurs, and the
fluxes are not truncated. The bound by the norms of the nested commutators grows as `1/g²`,
because `[B, [B, A]]` has a norm of this order, and with a truncation of the fluxes at `Λ` the
other nested commutator contributes a power of `Λ`.

The proof uses the conjugation of the diagonal energy by `e^{-i s (B + K)}`, to second order in `s`.
Its coefficients are `g² Σ_e J_e² χ`, of norm at most `2nq ‖B χ‖`, the sums `g² Σ_e ‖J_e χ‖` and
`g² Σ_e ‖x_e χ‖`, and the second differences of `A + M`; the energy of the state bounds them all.
Since `B` commutes with `K` and with every current, no commutator of `B` with `K` occurs.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.UniformTrotter.exists_secondDifference` — the second differences of the electric energy.
* `LGT.UniformTrotter.norm_strangStep_sub_le_of_energy` — the error of one step.
* `LGT.UniformTrotter.FluxHopping.norm_strangStep_pow_evolution_sub_le` — the error of `r` steps.
* `LGT.UniformTrotter.norm_strangStep_pow_evolution_sub_le` — the same without hopping terms.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

variable {E P X : Type*} [Fintype E] [Fintype P] [FluxSpace E X] {w : P → E → ℤ} {g : ℝ} {n q : ℕ}

/-! ### The magnetic energy as a sum of translations -/

/-- The translations of the magnetic energy, by `w_p` and by `-w_p`. -/
def signedShift (w : P → E → ℤ) : P ⊕ P → E → ℤ :=
  Sum.elim w fun p ↦ -w p

omit [Fintype E] in
theorem isShiftSum_magneticEnergy (w : P → E → ℤ) (g : ℝ) :
    IsShiftSum (X := X) (magneticEnergy w g) ((Fintype.card P / g ^ 2 : ℝ) : ℂ)
      (fun (_ : P ⊕ P) _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
      (fun k ↦ translate (signedShift w k)) := by
  intro ψ x
  rw [Fintype.sum_sum_type]
  simp only [signedShift, Sum.elim_inl, Sum.elim_inr]
  rw [magneticEnergy, magnetic, smul_apply, sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_add_distrib, smul_eq_mul]
  have h : ∀ p, ((2 - shift (w p) - star (shift (w p)) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ψ) x =
      2 * ψ x - (ψ (translate (w p) x) + ψ (translate (-w p) x)) := fun p ↦ by
    rw [sub_apply, sub_apply, two_apply, star_shift, lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, shift_apply, shift_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_add, ← Finset.mul_sum]
  push_cast
  ring

/-! ### Second differences of the electric energy -/

omit [Fintype P] in
private theorem electricEnergy_sub (x : X) (v : E → ℤ) :
    electricEnergy g x - electricEnergy g (translate v x) =
      -(g ^ 2 / 2 * (2 * ∑ e, (flux x e : ℝ) * v e + ∑ e, (v e : ℝ) ^ 2)) := by
  rw [electricEnergy, electricEnergy, ← mul_sub, ← mul_neg, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [flux_translate, Pi.add_apply]
  push_cast
  ring

/-- **The second differences of the electric energy.** Weighted by the coefficients of the
magnetic energy, the squares of the differences of `A` along the translations are bounded on
`ψ` by `17/12 (2nq ‖A ψ‖ + (3/4) g² q² N ‖ψ‖)`. -/
theorem exists_secondDifference (hg : g ≠ 0) (hw : IsSparse w n q) {ψ φ : ℓ²(X, ℂ)}
    (h : IsMul (electricEnergy g) ψ φ) :
    ∃ D : ℓ²(X, ℂ), (∀ x, ∑ k : P ⊕ P, ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ *
        (electricEnergy g x - electricEnergy g (translate (signedShift w k) x)) ^ 2 *
          ‖ψ (translate (signedShift w k) x)‖ ≤ ‖D x‖) ∧
      ‖D‖ ≤ 17 / 12 * (2 * n * q * ‖φ‖ + 3 / 4 * g ^ 2 * q ^ 2 * Fintype.card P * ‖ψ‖) := by
  have hg2 : 0 < g ^ 2 := by positivity
  set N : ℝ := ((Fintype.card P : ℕ) : ℝ) with hN
  set c : ℝ := ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ with hcdef
  have hc : c = (g ^ 2)⁻¹ / 2 := by
    rw [hcdef, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  set d : X → P → ℝ := fun x p ↦ ∑ e, (flux x e : ℝ) * w p e with hd
  set s : P → ℝ := fun p ↦ ∑ e, (w p e : ℝ) ^ 2 with hs
  have hs0 : ∀ p, 0 ≤ s p := fun p ↦ Finset.sum_nonneg fun e _ ↦ by positivity
  have hsq : ∀ p, s p ≤ q := fun p ↦
    (Finset.sum_le_sum fun e _ ↦ hw.sq_le_abs p e).trans (hw.sum_abs_le p)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set G : X → ℝ := fun x ↦ g ^ 2 * ∑ p, (d x p ^ 2 + (q : ℝ) ^ 2 / 4) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦
    mul_nonneg hg2.le (Finset.sum_nonneg fun p _ ↦ by positivity)
  have hω : ∀ x (p : P), c * (electricEnergy g x - electricEnergy g (translate (w p) x)) ^ 2 +
      c * (electricEnergy g x - electricEnergy g (translate (-w p) x)) ^ 2 =
        g ^ 2 * (d x p ^ 2 + s p ^ 2 / 4) := fun x p ↦ by
    have h1 : ∑ e, (flux x e : ℝ) * ((-w p) e : ℤ) = -d x p := by
      rw [hd, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Pi.neg_apply]; push_cast; ring
    have h2 : ∑ e, (((-w p) e : ℤ) : ℝ) ^ 2 = s p :=
      Finset.sum_congr rfl fun e _ ↦ by rw [Pi.neg_apply]; push_cast; ring
    rw [electricEnergy_sub, electricEnergy_sub, h1, h2, hc]
    change (g ^ 2)⁻¹ / 2 * (-(g ^ 2 / 2 * (2 * d x p + s p))) ^ 2 + _ = _
    field_simp
    ring
  -- the sum of the weights
  have hsumω : ∀ x, ∑ k : P ⊕ P,
      c * (electricEnergy g x - electricEnergy g (translate (signedShift w k) x)) ^ 2 ≤ G x :=
    fun x ↦ by
    simp only [hG]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [signedShift, Sum.elim_inl, Sum.elim_inr]
    rw [hω]
    have := pow_le_pow_left₀ (hs0 p) (hsq p) 2
    exact mul_le_mul_of_nonneg_left (by linarith) hg2.le
  -- the sum of the weights is bounded by the electric energy
  have hGle : ∀ x, G x ≤ 2 * n * q * electricEnergy g x + g ^ 2 * q ^ 2 * N / 4 := fun x ↦ by
    have h1 : ∀ p, d x p ^ 2 ≤ q * ∑ e, |(w p e : ℝ)| * (flux x e : ℝ) ^ 2 := fun p ↦ by
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun e ↦ (flux x e : ℝ) * w p e) (f := fun e ↦ |(w p e : ℝ)|)
        (g := fun e ↦ |(w p e : ℝ)| * (flux x e : ℝ) ^ 2) (fun e _ ↦ abs_nonneg _)
        (fun e _ ↦ by positivity)
        (fun e _ ↦ by rw [mul_pow, ← mul_assoc, abs_mul_abs_self]; exact (by ring_nf; rfl))
      exact h.trans (mul_le_mul_of_nonneg_right (hw.sum_abs_le p)
        (Finset.sum_nonneg fun e _ ↦ by positivity))
    have h2 : ∑ p, d x p ^ 2 ≤ n * q * ∑ e, (flux x e : ℝ) ^ 2 := by
      calc ∑ p, d x p ^ 2 ≤ ∑ p, q * ∑ e, |(w p e : ℝ)| * (flux x e : ℝ) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ h1 p
        _ = q * ∑ e, (∑ p, |(w p e : ℝ)|) * (flux x e : ℝ) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp only [Finset.sum_mul]
        _ ≤ q * ∑ e, (n : ℝ) * (flux x e : ℝ) ^ 2 := by
            gcongr with e _
            exact hw.sum_abs_le' e
        _ = _ := by rw [← Finset.mul_sum]; ring
    simp only [hG, electricEnergy]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left h2 hg2.le
    linarith
  -- the sum of the weights after a translation
  have hGshift : ∀ y (k : P ⊕ P),
      G (translate (-signedShift w k) y) ≤ 2 * G y + 2 * (g ^ 2 * q ^ 2 * N) :=
    fun y k ↦ by
    set a : P → ℝ := fun p' ↦ ∑ e, (signedShift w k e : ℝ) * w p' e with ha
    have hv : ∀ p', |a p'| ≤ q := fun p' ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hw.sum_abs_le p'))
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rcases k with p | p
      · exact hw.abs_le_one' p e
      · simpa [signedShift] using hw.abs_le_one' p e
    have h1 : ∀ p', d (translate (-signedShift w k) y) p' ^ 2 ≤ 2 * d y p' ^ 2 + 2 * (q : ℝ) ^ 2 :=
      fun p' ↦ by
      have e1 : d (translate (-signedShift w k) y) p' = d y p' - a p' := by
        simp only [hd, ha, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [flux_translate, Pi.add_apply, Pi.neg_apply]; push_cast; ring
      have e2 : a p' ^ 2 ≤ (q : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv p') 2
      rw [e1]
      nlinarith [sq_nonneg (d y p' + a p')]
    calc G (translate (-signedShift w k) y)
        ≤ g ^ 2 * ∑ p', (2 * (d y p' ^ 2 + (q : ℝ) ^ 2 / 4) + 2 * (q : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p' _ ↦ ?_) hg2.le
          linarith [h1 p', sq_nonneg (q : ℝ)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          simp only [hG]
          ring
  -- the bound of the norm
  set M : X → ℝ := fun y ↦
    17 / 12 * (2 * n * q * electricEnergy g y + 3 / 4 * g ^ 2 * q ^ 2 * N) with hM
  have ha0 : ∀ y : X, 0 ≤ electricEnergy g y := fun y ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ by positivity)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hM0 : ∀ y, 0 ≤ M y := fun y ↦ by
    have := ha0 y
    positivity
  obtain ⟨D, hD, hDn⟩ := exists_shiftSum_bound (X := X) (K := P ⊕ P)
    (σ := fun k ↦ translate (signedShift w k))
    (ω := fun k x ↦ c * (electricEnergy g x - electricEnergy g (translate (signedShift w k) x)) ^ 2)
    (G := G) (M := M) (u := ψ)
    (η := ((17 / 12 : ℝ) : ℂ) • (((2 * n * q : ℝ) : ℂ) • φ +
      ((3 / 4 * g ^ 2 * q ^ 2 * N : ℝ) : ℂ) • ψ))
    (fun k x ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) hsumω (fun y ↦ by
      have h0 : ∀ k : P ⊕ P, translate (signedShift w k) (translate (-signedShift w k) y) = y :=
        fun k ↦ by rw [← translate_add, neg_add_cancel, translate_zero]
      have h1 : ∀ k : P ⊕ P, c * (electricEnergy g (translate (-signedShift w k) y) -
          electricEnergy g (translate (signedShift w k) (translate (-signedShift w k) y))) ^ 2 =
          c * (electricEnergy g y - electricEnergy g (translate (-signedShift w k) y)) ^ 2 :=
        fun k ↦ by rw [h0, ← neg_sub, neg_sq]
      have h2 : ∑ k : P ⊕ P,
          c * (electricEnergy g y - electricEnergy g (translate (-signedShift w k) y)) ^ 2 =
          ∑ k : P ⊕ P,
            c * (electricEnergy g y - electricEnergy g (translate (signedShift w k) y)) ^ 2 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
        simp only [signedShift, Sum.elim_inl, Sum.elim_inr, neg_neg]
      have h3 : 0 ≤ 2 * G y + 2 * (g ^ 2 * q ^ 2 * N) := by
        have := hG0 y
        positivity
      simp only [translate_symm_apply]
      calc ∑ k, G (translate (-signedShift w k) y) *
              (c * (electricEnergy g (translate (-signedShift w k) y) -
                electricEnergy g
                  (translate (signedShift w k) (translate (-signedShift w k) y))) ^ 2)
          ≤ ∑ k, (2 * G y + 2 * (g ^ 2 * q ^ 2 * N)) *
              (c * (electricEnergy g y -
                electricEnergy g (translate (-signedShift w k) y)) ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [h1]
            exact mul_le_mul_of_nonneg_right (hGshift y k)
              (mul_nonneg (norm_nonneg _) (sq_nonneg _))
        _ ≤ (2 * G y + 2 * (g ^ 2 * q ^ 2 * N)) * G y := by
            rw [← Finset.mul_sum, h2]
            exact mul_le_mul_of_nonneg_left (hsumω y) h3
        _ ≤ M y ^ 2 := by
            have h4 := hGle y
            have h5 : 0 ≤ g ^ 2 * q ^ 2 * N := by positivity
            have h6 := hG0 y
            have h7 : G y + g ^ 2 * q ^ 2 * N / 2 ≤
                2 * n * q * electricEnergy g y + 3 / 4 * g ^ 2 * q ^ 2 * N := by linarith
            have h8 := pow_le_pow_left₀ (by positivity) h7 2
            simp only [hM]
            rw [mul_pow]
            nlinarith [sq_nonneg (g ^ 2 * q ^ 2 * N), sq_nonneg (G y + g ^ 2 * q ^ 2 * N / 2)])
    (fun y ↦ le_of_eq (by
      rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
        Pi.smul_apply, Pi.smul_apply, h y]
      simp only [smul_eq_mul]
      rw [← mul_assoc, ← add_mul, ← mul_assoc, norm_mul]
      congr 1
      simp only [hM]
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      ring_nf))
  refine ⟨D, hD, hDn.trans ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-! ### The error of the product formula -/

section Step

variable {D : ℕ} (𝓚 : FluxHopping E X)

/-- **The energy bounds the terms of the Hamiltonian separately.** Let `ψ` be in the domain of
`A + M`, `‖(A + M + B + K) ψ‖ ≤ 𝓔 ‖ψ‖` and `‖ψ‖ ≤ ν`. With
`𝓜 = 𝓔 + ‖M‖ + ‖K‖ + max(1, g²) qN/2`, the electric and the magnetic energy, their commutator and
the second differences of the diagonal energy are bounded by multiples of `𝓜 ν`. -/
private theorem exists_energy_bounds (hg : g ≠ 0) (hw : IsSparse w n q) (hn : 1 ≤ n) (hq : 2 ≤ q)
    {ψ φ : ℓ²(X, ℂ)} (hφ : IsMul (𝓚.energy g) ψ φ) {𝓔 ν 𝓜 : ℝ} (h𝓔 : 0 ≤ 𝓔)
    (hE : ‖φ + 𝓚.boundedPart w g ψ‖ ≤ 𝓔 * ‖ψ‖) (hν : ‖ψ‖ ≤ ν)
    (h𝓜 : 𝓜 = 𝓔 + 𝓚.potBound + Fintype.card E * 𝓚.bound +
      max 1 (g ^ 2) * (q * Fintype.card P / 2)) :
    ∃ η : E → ℓ²(X, ℂ), (∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) ψ (η e)) ∧
      ‖magneticEnergy w g ψ‖ ≤ 𝓜 * ν ∧
      ‖commutator w g ψ η‖ ≤ (n * q + 1) * (𝓜 * ν) ∧
      g ^ 2 * ∑ e, ‖η e‖ ≤ 𝓜 * ν + g ^ 2 / 2 * Fintype.card E * ν ∧
      (∃ D₁ : ℓ²(X, ℂ), (∀ x, ∑ k : P ⊕ P, ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ *
        (𝓚.energy g x - 𝓚.energy g (translate (signedShift w k) x)) ^ 2 *
          ‖ψ (translate (signedShift w k) x)‖ ≤ ‖D₁ x‖) ∧
        ‖D₁‖ ≤ 119 / 24 * (n * q) * (𝓜 * ν)) ∧
      ∃ D₂ : ℓ²(X, ℂ), (∀ x, ∑ e, ‖𝓚.coeff e x‖ *
        (𝓚.energy g x - 𝓚.energy g (𝓚.perm e x)) ^ 2 * ‖ψ (𝓚.perm e x)‖ ≤ ‖D₂ x‖) ∧
        ‖D₂‖ ≤ 5 / 2 * 𝓚.bound * (4 * g ^ 2 * (𝓜 * ν) +
          Fintype.card E * (g ^ 4 + 4 * 𝓚.stepBound ^ 2) * ν) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hκ0 := 𝓚.bound_nonneg
  have hβ0 := 𝓚.potBound_nonneg
  set N : ℝ := ((Fintype.card P : ℕ) : ℝ) with hN
  set 𝓔' : ℝ := 𝓔 + 𝓚.potBound + Fintype.card E * 𝓚.bound with h𝓔'
  have h𝓔'0 : 0 ≤ 𝓔' := by positivity
  set m : ℝ := n * q with hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm2 : 2 ≤ m := by nlinarith
  have hqm : (q : ℝ) ≤ m := by nlinarith
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hqN : 0 ≤ q * N / 2 := by positivity
  have h𝓜1 : 𝓔' + q * N / 2 ≤ 𝓜 := by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (g ^ 2)) hqN
    linarith
  have h𝓜2 : g ^ 2 * (q * N / 2) ≤ 𝓜 := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (g ^ 2)) hqN
    linarith
  have h𝓜0 : 0 ≤ 𝓜 := by linarith
  have h𝓜sq : 𝓔' ^ 2 + q * N / 2 ≤ 𝓜 ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h𝓜1 2)
    rcases Nat.eq_zero_or_pos (Fintype.card P) with h0 | h0
    · have : N = 0 := by rw [hN, h0, Nat.cast_zero]
      rw [this]
      simp
    · have h1 : (1 : ℝ) ≤ N := by
        rw [hN]
        exact_mod_cast h0
      have h2 : 1 ≤ q * N / 2 := by nlinarith
      nlinarith [mul_nonneg h𝓔'0 hqN]
  -- the electric energy of the state
  have hv := 𝓚.isMul_electricEnergy hφ
  set v := φ - 𝓚.potOp ψ with hvdef
  obtain ⟨η, ζ, hf, hvζ⟩ := exists_isFlux hg hv
  have hE' : ‖v + magneticEnergy w g ψ‖ ≤ 𝓔' * ‖ψ‖ := by
    have h1 : v + magneticEnergy w g ψ =
        φ + 𝓚.boundedPart w g ψ - 𝓚.potOp ψ - 𝓚.op ψ := by
      rw [hvdef, FluxHopping.boundedPart, add_apply]
      abel
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add hE (𝓚.norm_potOp_apply_le ψ))) (𝓚.norm_op_apply_le ψ)).trans (le_of_eq ?_))
    rw [h𝓔']
    ring
  have h1 := hf.energy_le hg hw (𝓔 := 𝓔') (by rw [← hvζ]; exact hE')
  rw [← hvζ] at h1
  have h2 : (𝓔' ^ 2 + q * N / 2) * ‖ψ‖ ^ 2 ≤ (𝓜 * ‖ψ‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h𝓜sq (by positivity)
  have h3 : 0 ≤ g ^ 2 * ∑ e, (inner ℂ (η e) (magneticEnergy w g (η e))).re :=
    mul_nonneg hg2.le (Finset.sum_nonneg fun e _ ↦
      re_inner_magnetic_nonneg (isCommutingUnitary_shift w) (by positivity) _)
  have hνs : 𝓜 * ‖ψ‖ ≤ 𝓜 * ν := mul_le_mul_of_nonneg_left hν h𝓜0
  have h0 : 0 ≤ 𝓜 * ‖ψ‖ := by positivity
  have hvs : ‖v‖ ≤ 𝓜 * ‖ψ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) h0).1 ?_
    have := sq_nonneg ‖magneticEnergy w g ψ‖
    linarith
  refine ⟨η, hf.first, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ((sq_le_sq₀ (norm_nonneg _) h0).1 ?_) hνs
    have := sq_nonneg ‖v‖
    linarith
  · have h4 := norm_commutator_le (ψ := ψ) (η := η) hg hw (a := m * (𝓜 * ‖ψ‖))
      (by positivity) (by
        have h5 : g ^ 2 * ∑ e, (inner ℂ (η e) (magneticEnergy w g (η e))).re ≤
            (𝓜 * ‖ψ‖) ^ 2 := by
          have := sq_nonneg ‖v‖
          have := sq_nonneg ‖magneticEnergy w g ψ‖
          linarith
        calc 2 * n * q * (g ^ 2 * ∑ e, (inner ℂ (η e) (magneticEnergy w g (η e))).re)
            ≤ 2 * n * q * (𝓜 * ‖ψ‖) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = 2 * m * (𝓜 * ‖ψ‖) ^ 2 := by rw [hm]; ring
          _ ≤ m * m * (𝓜 * ‖ψ‖) ^ 2 := by gcongr
          _ = _ := by ring)
    have h6 : q * N / 2 * ‖ψ‖ ≤ 𝓜 * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc _ ≤ m * (𝓜 * ‖ψ‖) + q * N / 2 * ‖ψ‖ := h4
      _ ≤ (m + 1) * (𝓜 * ‖ψ‖) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hνs (by positivity)
  · refine hf.sum_norm_le.trans ?_
    rw [← hvζ]
    exact add_le_add (hvs.trans hνs) (mul_le_mul_of_nonneg_left hν (by positivity))
  · obtain ⟨D₁, hD, hDn⟩ := exists_secondDifference hg hw hv
    refine ⟨D₁, fun x ↦ ?_, hDn.trans ?_⟩
    · simpa only [FluxHopping.energy, 𝓚.pot_translate, add_sub_add_right_eq_sub] using hD x
    · have h4 : 3 / 4 * g ^ 2 * q ^ 2 * N * ‖ψ‖ ≤ 3 / 2 * m * (𝓜 * ‖ψ‖) := by
        calc 3 / 4 * g ^ 2 * q ^ 2 * N * ‖ψ‖ =
              3 / 2 * q * (g ^ 2 * (q * N / 2)) * ‖ψ‖ := by ring
          _ ≤ 3 / 2 * m * 𝓜 * ‖ψ‖ := by gcongr
          _ = _ := by ring
      have h5 : 2 * n * q * ‖v‖ ≤ 2 * m * (𝓜 * ‖ψ‖) := by
        calc 2 * n * q * ‖v‖ = 2 * m * ‖v‖ := by rw [hm]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hvs (by positivity)
      calc _ ≤ 17 / 12 * (2 * m * (𝓜 * ‖ψ‖) + 3 / 2 * m * (𝓜 * ‖ψ‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            linarith
        _ = 119 / 24 * m * (𝓜 * ‖ψ‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hνs (by positivity)
  · obtain ⟨D₂, hD, hDn⟩ := 𝓚.exists_secondDifference g hv
    exact ⟨D₂, hD, hDn.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hvs.trans hνs) (by positivity))
      (mul_le_mul_of_nonneg_left hν (by positivity))) (by positivity))⟩

/-- The polynomial inequality that collects the terms of the error of one step. -/
private theorem step_bound_le {m κ δ G gs N K R : ℝ} {D : ℝ} (hm : 2 ≤ m) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hgs : 0 ≤ gs) (hG1 : 1 ≤ G) (hG2 : gs ≤ G) (hN : 0 ≤ N) (hK0 : 0 ≤ K)
    (hK : K ≤ R) (hNR : G * N / 2 ≤ R) :
    (κ * (9 / 2 * m * K + gs * N + κ * (gs * N)) +
        2 * D * κ ^ 2 * (13 / 4 * K + (5 / 2 + κ) * (gs / 2 * N) + N * δ)) / 12 +
      5 / 2 * κ * (4 * gs * K + N * (gs ^ 2 + 4 * δ ^ 2)) / 24 ≤
      (κ * (m / 2 + G + δ ^ 2 + κ) + D * κ ^ 2 * (1 + δ + κ)) * R := by
  have hR : 0 ≤ R := hK0.trans hK
  have h1 : gs * N ≤ 2 * R := by nlinarith
  have h2 : N ≤ 2 * R := by nlinarith
  have h3 : gs * K ≤ G * R := mul_le_mul hG2 hK hK0 (by linarith)
  have h4 : N * gs ^ 2 ≤ 2 * (G * R) := by
    calc N * gs ^ 2 = gs * (gs * N) := by ring
      _ ≤ G * (2 * R) := mul_le_mul hG2 h1 (by positivity) (by linarith)
      _ = _ := by ring
  have h5 : m * K ≤ m * R := mul_le_mul_of_nonneg_left hK (by linarith)
  have h6 : N * δ ^ 2 ≤ 2 * R * δ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h7 : N * δ ≤ 2 * R * δ := mul_le_mul_of_nonneg_right h2 hδ
  have h8 : κ * (gs * N) ≤ κ * (2 * R) := mul_le_mul_of_nonneg_left h1 hκ
  have h9 : 2 * R ≤ m * R := mul_le_mul_of_nonneg_right hm hR
  have h10 : 0 ≤ G * R := mul_nonneg (by linarith) hR
  have h11 : 0 ≤ R * δ ^ 2 := by positivity
  have h12 : 0 ≤ R * δ := by positivity
  have h13 : 0 ≤ R * κ := by positivity
  have k1 : (9 / 2 * m * K + gs * N + κ * (gs * N)) / 12 +
      5 / 2 * (4 * gs * K + N * (gs ^ 2 + 4 * δ ^ 2)) / 24 ≤ (m / 2 + G + δ ^ 2 + κ) * R := by
    nlinarith
  have k2 : 2 * (13 / 4 * K + (5 / 2 + κ) * (gs / 2 * N) + N * δ) / 12 ≤ (1 + δ + κ) * R := by
    nlinarith
  have k3 := mul_le_mul_of_nonneg_left k1 hκ
  have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ D * κ ^ 2)
  linarith

/-- The polynomial inequality for the part of the error that the magnetic energy alone gives. -/
private theorem magnetic_step_bound_le {m K τ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hτ1 : m * τ ≤ 1) (hτ2 : τ ≤ 1 / 2) :
    119 / 24 * m * K / 24 * τ ^ 3 + m / 2 * (K / 3 * τ ^ 3 + (m + 1) * K / 8 * τ ^ 4 +
      119 / 24 * m * K / 40 * τ ^ 5) ≤ m * K * τ ^ 3 * (1 / 2) := by
  have h2 : m * τ * τ ≤ 1 / 2 := by nlinarith
  calc _ = m * K * τ ^ 3 * (119 / 576 + 1 / 6 + (m * τ + τ) / 16 +
        119 / 1920 * (m * τ * τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The bound of the magnetic energy after the phases, for a short step. -/
private theorem magnetic_growth_le {m K s τ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hsτ : s ≤ τ) (hτ1 : m * τ ≤ 1) (hτ2 : τ ≤ 1 / 2) :
    K + s / 2 * ((m + 1) * K) + (s / 2) ^ 2 / 2 * (119 / 24 * m * K) ≤ 9 / 4 * K := by
  have h2 : m * s ≤ 1 := (mul_le_mul_of_nonneg_left hsτ hm).trans hτ1
  have h3 : s ≤ 1 / 2 := hsτ.trans hτ2
  have h4 : m * s * s ≤ 1 / 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h2 hK
  have h6 := mul_le_mul_of_nonneg_right h3 hK
  have h7 := mul_le_mul_of_nonneg_right h4 hK
  linarith

/-- **The error of one step of the product formula, uniformly in the coupling.** Let `u` solve
`u' = -i (A + M + B + K) u` in the domain of `A`, with `‖u(t)‖ ≤ ν` and
`‖(A + M + B + K) u(t)‖ ≤ 𝓔 ‖u(t)‖`. Let `κ` bound the hopping amplitudes, `δ` the change of the
potential in a hop, let every hop commute with all but `D` others, and let `n q τ ≤ 1`. Then

`‖S(τ) u(t) - u(t + τ)‖ ≤ τ³ ((nq/2) 𝓜 +
  (κ (nq/2 + max(1, g²) + δ² + κ) + D κ² (1 + δ + κ)) (𝓜 + max(1, g²) |E|/2)) ν`,

`𝓜 = 𝓔 + ‖M‖ + |E| κ + max(1, g²) qN/2`. -/
theorem norm_strangStep_sub_le_of_energy (hg : g ≠ 0) (hw : IsSparse w n q) (hn : 1 ≤ n)
    (hq : 2 ≤ q) (h𝓚 : 𝓚.IsLocal D) {u v : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • (v t + 𝓚.boundedPart w g (u t))) t)
    (hv : ∀ t, IsMul (𝓚.energy g) (u t) (v t)) {𝓔 ν 𝓜 : ℝ} (h𝓔 : 0 ≤ 𝓔)
    (hE : ∀ t, ‖v t + 𝓚.boundedPart w g (u t)‖ ≤ 𝓔 * ‖u t‖) (hν : ∀ t, ‖u t‖ ≤ ν)
    (h𝓜 : 𝓜 = 𝓔 + 𝓚.potBound + Fintype.card E * 𝓚.bound +
      max 1 (g ^ 2) * (q * Fintype.card P / 2))
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1) (t : ℝ) :
    ‖strangStep (𝓚.energy g) (𝓚.boundedPart w g) τ (u t) - u (t + τ)‖ ≤
      τ ^ 3 * (n * q / 2 * 𝓜 +
        (𝓚.bound * (n * q / 2 + max 1 (g ^ 2) + 𝓚.stepBound ^ 2 + 𝓚.bound) +
          D * 𝓚.bound ^ 2 * (1 + 𝓚.stepBound + 𝓚.bound)) *
            (𝓜 + max 1 (g ^ 2) * Fintype.card E / 2)) * ν := by
  have hg2 : 0 < g ^ 2 := by positivity
  set κ := 𝓚.bound with hκ
  set δ := 𝓚.stepBound with hδ
  have hκ0 : 0 ≤ κ := 𝓚.bound_nonneg
  have hδ0 : 0 ≤ δ := 𝓚.stepBound_nonneg
  set NE : ℝ := ((Fintype.card E : ℕ) : ℝ) with hNE
  have hNE0 : 0 ≤ NE := Nat.cast_nonneg _
  set m : ℝ := n * q with hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm2 : 2 ≤ m := by nlinarith
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans (hν 0)
  have h𝓜0 : 0 ≤ 𝓜 := by
    have := 𝓚.potBound_nonneg
    rw [h𝓜]
    positivity
  have hτ2 : τ ≤ 1 / 2 := by nlinarith
  set K : ℝ := 𝓜 * ν with hK
  have hK0 : 0 ≤ K := by positivity
  -- the constant part of the double commutator and of the second differences
  set W : ℝ := κ * (9 / 2 * m * K + g ^ 2 * NE * ν + κ * (g ^ 2 * NE * ν)) +
    2 * D * κ ^ 2 * (13 / 4 * K + (5 / 2 + κ) * (g ^ 2 / 2 * NE * ν) + NE * δ * ν) with hW
  set d : ℝ := 5 / 2 * κ * (4 * g ^ 2 * K + NE * (g ^ 4 + 4 * δ ^ 2) * ν) with hd
  have hbd := fun s ↦ exists_energy_bounds 𝓚 hg hw hn hq (hv s) h𝓔 (hE s) (hν s) h𝓜
  choose η hη hB1 hC1 hη1 hD₁ hD₂ using hbd
  choose D₁ hD₁ hD₁n using hD₁
  choose D₂ hD₂ hD₂n using hD₂
  -- the magnetic energy after the phases
  have hBχ : ∀ s t', 0 ≤ s → ‖magneticEnergy w g (phase (𝓚.energy g) (s / 2) (u t'))‖ ≤
      K + s / 2 * ((m + 1) * K) + (s / 2) ^ 2 / 2 * (119 / 24 * m * K) := fun s t' hs ↦ by
    have h2 := (isShiftSum_magneticEnergy w g).norm_apply_phase_le (h := s / 2) (hD₁ t')
      (by positivity) (hv _) (𝓚.isMul_energy_magneticEnergy (w := w) hg (hη t') (hv t'))
    refine h2.trans ?_
    have h3 := hB1 t'
    have h4 := hC1 t'
    have h5 := hD₁n t'
    gcongr
  have hpoly : ∀ s, 0 ≤ s → s ≤ τ →
      K + s / 2 * ((m + 1) * K) + (s / 2) ^ 2 / 2 * (119 / 24 * m * K) ≤ 9 / 4 * K :=
    fun s h0 h1 ↦ magnetic_growth_le (by linarith) hK0 h0 h1 hτ1 hτ2
  -- the conjugation of the diagonal energy
  have hz : ∀ s, 0 ≤ s → s ≤ τ → ∀ t', ∃ z,
      IsMul (𝓚.energy g) (expI (𝓚.boundedPart w g) s (phase (𝓚.energy g) (s / 2) (u t')))
        (expI (𝓚.boundedPart w g) s (phase (𝓚.energy g) (s / 2) (v t') + z)) ∧
      ‖z + (Complex.I * s) • 𝓚.totalCommutator w g (phase (𝓚.energy g) (s / 2) (u t'))
        (fun e ↦ phase (𝓚.energy g) (s / 2) (η t' e))‖ ≤ s ^ 2 / 2 *
          (2 * m * (K + s / 2 * ((m + 1) * K) + (s / 2) ^ 2 / 2 * (119 / 24 * m * K)) + W) :=
    fun s h0 h1 t' ↦ by
    have hχν : ‖phase (𝓚.energy g) (s / 2) (u t')‖ ≤ ν := by
      rw [norm_phase_apply]
      exact hν t'
    have h2 : g ^ 2 * ∑ e, ‖fluxCurrent w g e (phase (𝓚.energy g) (s / 2) (u t'))‖ ≤
        m * (9 / 4 * K) + g ^ 2 / 2 * NE * ν := by
      refine (sum_norm_fluxCurrent_le hg hw _).trans (add_le_add
        (mul_le_mul_of_nonneg_left ((hBχ s t' h0).trans (hpoly s h0 h1)) (by positivity))
        (mul_le_mul_of_nonneg_left hχν (by positivity)))
    obtain ⟨z, hz, hz'⟩ := 𝓚.exists_conjugation_le hg hw h𝓚
      (fun e ↦ (hη t' e).phase_apply (𝓚.energy g) (s / 2)) ((hv t').phase_apply _ (s / 2)) hχν
      (by simp only [norm_phase_apply]; exact hη1 t') h2 (hBχ s t' h0) h0
    refine ⟨z, hz, hz'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    have h3 : m * s ≤ 1 := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hτ1
    have h4 : s ≤ 1 / 2 := h1.trans hτ2
    have h5 : s * (m * (9 / 4 * K)) ≤ 9 / 4 * K := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 9 / 4 * K)
      linarith
    have h6 : s * (g ^ 2 / 2 * NE * ν) ≤ 1 / 2 * (g ^ 2 / 2 * NE * ν) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h7 : s * (g ^ 2 * NE * κ * ν) ≤ 1 / 2 * (g ^ 2 * NE * κ * ν) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h8 : K + g ^ 2 / 2 * NE * ν + s * (m * (9 / 4 * K) + g ^ 2 / 2 * NE * ν +
        g ^ 2 * NE * κ * ν) + g ^ 2 / 2 * NE * ν + NE * δ * ν ≤
        13 / 4 * K + (5 / 2 + κ) * (g ^ 2 / 2 * NE * ν) + NE * δ * ν := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * D * κ ^ 2)
    rw [hW]
    linarith
  choose! z hz hzn using hz
  -- one step, starting at `t`
  have hstep := norm_strangStep_sub_le (f := 𝓚.energy g) (𝓚.isSelfAdjoint_boundedPart (w := w))
    (u := fun s ↦ u (t + s)) (v := fun s ↦ v (t + s))
    (fun s ↦ (hu (t + s)).comp_const_add t s) (fun s ↦ hv _) hτ
    (z := fun s ↦ z s (t + (τ - s))) (fun s h0 h1 ↦ hz s h0 h1 _)
    (b := fun s ↦ 119 / 24 * m * K / 24 * s ^ 3 + m / 2 * (K / 3 * s ^ 3 +
      (m + 1) * K / 8 * s ^ 4 + 119 / 24 * m * K / 40 * s ^ 5) + (W / 12 + d / 24) * s ^ 3)
    (b' := fun s ↦ (s / 2) ^ 2 / 2 * (119 / 24 * m * K) + (s / 2) ^ 2 / 2 * d +
      1 / 2 * (s ^ 2 / 2 * (2 * m *
        (K + s / 2 * ((m + 1) * K) + (s / 2) ^ 2 / 2 * (119 / 24 * m * K)) + W)))
    (by simp) (fun s ↦ by
      have h3 := (hasDerivAt_pow 3 s).const_mul (119 / 24 * m * K / 24)
      have h3' := (hasDerivAt_pow 3 s).const_mul (K / 3)
      have h4 := (hasDerivAt_pow 4 s).const_mul ((m + 1) * K / 8)
      have h5 := (hasDerivAt_pow 5 s).const_mul (119 / 24 * m * K / 40)
      have h6 := (hasDerivAt_pow 3 s).const_mul (W / 12 + d / 24)
      refine ((h3.add (((h3'.add h4).add h5).const_mul (m / 2))).add h6).congr_deriv ?_
      push_cast
      ring)
    (fun s hs0 hs1 ↦ by
      set t' := t + (τ - s) with ht'
      have hv' := (hv t').phase_apply (𝓚.energy g) (s / 2)
      have hη' := fun e ↦ (hη t' e).phase_apply (𝓚.energy g) (s / 2)
      have h1 := (isShiftSum_magneticEnergy w g).norm_bracket_le (hD₁ t') (s / 2) (hv t')
        (𝓚.isMul_energy_magneticEnergy hg hη' hv')
      have h2 := 𝓚.isShiftSum_op.norm_bracket_le (hD₂ t') (s / 2) (hv t')
        (𝓚.isMul_energy_op g hη' hv')
      have h3 := hzn s hs0 hs1 t'
      set χ := phase (𝓚.energy g) (s / 2) (u t') with hχ
      set C₁ := commutator w g χ fun e ↦ phase (𝓚.energy g) (s / 2) (η t' e) with hC₁
      rw [FluxHopping.totalCommutator, ← hC₁] at h3
      set C₂ := ((g ^ 2 : ℝ) : ℂ) • ∑ e, 𝓚.current e (phase (𝓚.energy g) (s / 2) (η t' e)) +
        (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, 𝓚.curvature e χ + ∑ e, 𝓚.potCurrent e χ) with hC₂
      have hsplit : -Complex.I • 𝓚.boundedPart w g χ +
          Complex.I • phase (𝓚.energy g) (s / 2) (𝓚.boundedPart w g (u t')) -
            (Complex.I / 2) • z s t' =
          (-Complex.I • magneticEnergy w g χ + Complex.I • phase (𝓚.energy g) (s / 2)
            (magneticEnergy w g (u t')) - ((s / 2 : ℝ) : ℂ) • C₁) +
          (-Complex.I • 𝓚.op χ + Complex.I • phase (𝓚.energy g) (s / 2)
            (𝓚.op (u t')) - ((s / 2 : ℝ) : ℂ) • C₂) -
              (Complex.I / 2) • (z s t' + (Complex.I * s) • (C₁ + C₂)) := by
        have hI : Complex.I / 2 * (Complex.I * s) = -((s / 2 : ℝ) : ℂ) := by
          push_cast
          linear_combination ((s : ℂ) / 2) * Complex.I_mul_I
        rw [smul_add (Complex.I / 2), smul_smul, hI, FluxHopping.boundedPart, add_apply, add_apply,
          map_add]
        module
      have hzn' : ‖(Complex.I / 2) • (z s t' + (Complex.I * s) • (C₁ + C₂))‖ =
          1 / 2 * ‖z s t' + (Complex.I * s) • (C₁ + C₂)‖ := by
        rw [norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      rw [hsplit]
      refine (norm_sub_le _ _).trans ?_
      rw [hzn']
      exact add_le_add ((norm_add_le _ _).trans (add_le_add
        (h1.trans (mul_le_mul_of_nonneg_left (hD₁n t') (by positivity)))
        (h2.trans (mul_le_mul_of_nonneg_left (hD₂n t') (by positivity)))))
        (mul_le_mul_of_nonneg_left h3 (by norm_num)))
  rw [add_zero] at hstep
  refine hstep.trans ?_
  have h3 := magnetic_step_bound_le (by linarith) hK0 hτ hτ1 hτ2
  have hG0 : (0 : ℝ) ≤ max 1 (g ^ 2) := zero_le_one.trans (le_max_left _ _)
  have h4 := step_bound_le (K := 𝓜) (R := 𝓜 + max 1 (g ^ 2) * NE / 2) (D := D) hm2 hκ0 hδ0
    (Nat.cast_nonneg _) hg2.le (le_max_left 1 (g ^ 2)) (le_max_right 1 (g ^ 2)) hNE0 h𝓜0
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left h𝓜0)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hν0)
    (by positivity : 0 ≤ τ ^ 3)
  have h6 : (W / 12 + d / 24) * τ ^ 3 = τ ^ 3 * (((κ * (9 / 2 * m * 𝓜 + g ^ 2 * NE +
      κ * (g ^ 2 * NE)) + 2 * D * κ ^ 2 * (13 / 4 * 𝓜 + (5 / 2 + κ) * (g ^ 2 / 2 * NE) +
        NE * δ)) / 12 +
          5 / 2 * κ * (4 * g ^ 2 * 𝓜 + NE * ((g ^ 2) ^ 2 + 4 * δ ^ 2)) / 24) * ν) := by
    rw [hW, hd, hK]
    ring
  rw [h6]
  refine (add_le_add h3 h5).trans (le_of_eq ?_)
  rw [hK]
  ring

end Step

/-- **The eigenvalues** of `A + M + B + K` are at least `-(‖M‖ + ‖K‖)`: `A` and `B` are
nonnegative. -/
theorem FluxHopping.neg_le_eigenvalue (𝓚 : FluxHopping E X) {ψ : ℓ²(X, ℂ)} (h0 : ψ ≠ 0) {ε : ℝ}
    (hε : ∀ x, 𝓚.energy g x * ψ x + 𝓚.boundedPart w g ψ x = ε * ψ x) :
    -(𝓚.potBound + Fintype.card E * 𝓚.bound) ≤ ε := by
  have hv : IsMul (𝓚.energy g) ψ ((ε : ℂ) • ψ - 𝓚.boundedPart w g ψ) := fun x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hε x]
    ring
  have h1 : 0 ≤ (inner ℂ ψ ((ε : ℂ) • ψ - 𝓚.boundedPart w g ψ - 𝓚.potOp ψ)).re := by
    rw [lp.inner_eq_tsum]
    have : ∀ x, inner ℂ (ψ x)
        (((ε : ℂ) • ψ - 𝓚.boundedPart w g ψ - 𝓚.potOp ψ : ℓ²(X, ℂ)) x) =
        ((electricEnergy g x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      rw [𝓚.isMul_electricEnergy hv x, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
      push_cast
      ring
    simp only [this]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    exact tsum_nonneg fun x ↦ mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun e _ ↦ sq_nonneg _)) (by positivity)
  have h2 : 0 ≤ (inner ℂ ψ (magneticEnergy w g ψ)).re :=
    re_inner_magnetic_nonneg (isCommutingUnitary_shift w) (by positivity) ψ
  have hb : ∀ {c : ℝ} {χ : ℓ²(X, ℂ)}, ‖χ‖ ≤ c * ‖ψ‖ → -(c * ‖ψ‖ ^ 2) ≤ (inner ℂ ψ χ).re :=
    fun {c χ} h ↦ by
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) ψ χ))).1
    nlinarith [norm_nonneg ψ, mul_le_mul_of_nonneg_left h (norm_nonneg ψ)]
  have h3 := hb (𝓚.norm_potOp_apply_le ψ)
  have h4 := hb (𝓚.norm_op_apply_le ψ)
  have h5 : (((‖ψ‖ : ℝ) : ℂ) ^ 2).re = ‖ψ‖ ^ 2 := by norm_cast
  rw [FluxHopping.boundedPart, add_apply, inner_sub_right, inner_sub_right, inner_add_right,
    Complex.sub_re, Complex.sub_re, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K] at h1
  have h6 : 0 ≤ ε * ‖ψ‖ ^ 2 - ((inner ℂ ψ (magneticEnergy w g ψ)).re +
      (inner ℂ ψ (𝓚.op ψ)).re) - (inner ℂ ψ (𝓚.potOp ψ)).re := by
    rw [← h5]
    exact h1
  refine le_of_mul_le_mul_right ?_ (by have := norm_pos_iff.2 h0; positivity : 0 < ‖ψ‖ ^ 2)
  linarith

/-- **The error of the product formula with hopping terms, uniformly in the coupling.** Let `ψ_j` be
orthonormal eigenvectors of `A + M + B + K` in `ℓ²(X)`, with energies `|ε_j| ≤ 𝓔`, and let
`u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let `κ` bound the hopping amplitudes, `δ` the change of the
potential in a hop, and let every hop commute with all but `D` others. Then `r` steps
`S(τ) = e^{-i τ (A + M) / 2} e^{-i τ (B + K)} e^{-i τ (A + M) / 2}`, `n q τ ≤ 1`, satisfy

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (rτ) τ² ((nq/2) 𝓜 +
  (κ (nq/2 + max(1, g²) + δ² + κ) + D κ² (1 + δ + κ)) (𝓜 + max(1, g²) |E|/2)) ‖u(0)‖`,

`𝓜 = 𝓔 + ‖M‖ + |E| κ + max(1, g²) qN/2`. -/
theorem FluxHopping.norm_strangStep_pow_evolution_sub_le (𝓚 : FluxHopping E X) {D : ℕ}
    (h𝓚 : 𝓚.IsLocal D) (hg : g ≠ 0) (hw : IsSparse w n q) (hn : 1 ≤ n) (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ j x, 𝓚.energy g x * ψ j x + 𝓚.boundedPart w g (ψ j) x = ε j * ψ j x) {𝓔 𝓜 : ℝ}
    (h𝓔 : 0 ≤ 𝓔) (hε𝓔 : ∀ j, |ε j| ≤ 𝓔) (h𝓜 : 𝓜 = 𝓔 + 𝓚.potBound + Fintype.card E * 𝓚.bound +
      max 1 (g ^ 2) * (q * Fintype.card P / 2)) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (𝓚.energy g) (𝓚.boundedPart w g) τ ^ r) (evolution ψ ε c 0) -
        evolution ψ ε c (r * τ)‖ ≤
      r * τ * τ ^ 2 * (n * q / 2 * 𝓜 +
        (𝓚.bound * (n * q / 2 + max 1 (g ^ 2) + 𝓚.stepBound ^ 2 + 𝓚.bound) +
          D * 𝓚.bound ^ 2 * (1 + 𝓚.stepBound + 𝓚.bound)) *
            (𝓜 + max 1 (g ^ 2) * Fintype.card E / 2)) * ‖evolution ψ ε c 0‖ := by
  have hsolve := linear_evolution (ε := ε) (ψ := ψ)
    (A := fun χ x ↦ 𝓚.energy g x * χ x + 𝓚.boundedPart w g χ x) (fun c x ↦ by
      simp only [map_sum, map_smul, sum_smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring) hε c
  have hv : ∀ t, evolution ψ ε (fun j ↦ ε j * c j) t =
      (evolution ψ ε (fun j ↦ ε j * c j) t - 𝓚.boundedPart w g (evolution ψ ε c t)) +
        𝓚.boundedPart w g (evolution ψ ε c t) := fun t ↦ (sub_add_cancel _ _).symm
  have hnorm : ∀ t, ‖evolution ψ ε (fun j ↦ ε j * c j) t‖ ≤ 𝓔 * ‖evolution ψ ε c t‖ := fun t ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, evolution, evolution, norm_sq_sum_smul ho, norm_sq_sum_smul ho, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hε𝓔 j) 2) (by positivity)
  have h := norm_strangStep_pow_sub_le (f := 𝓚.energy g) (B := 𝓚.boundedPart w g)
    𝓚.isSelfAdjoint_boundedPart (norm_strangStep_sub_le_of_energy 𝓚 hg hw hn hq h𝓚
      (u := evolution ψ ε c)
      (v := fun t ↦ evolution ψ ε (fun j ↦ ε j * c j) t - 𝓚.boundedPart w g (evolution ψ ε c t))
      (fun t ↦ by
        rw [← hv]
        exact hasDerivAt_evolution ψ ε c t)
      (fun t x ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, hsolve]
        ring) h𝓔 (fun t ↦ by
        rw [← hv]
        exact hnorm t) (fun t ↦ (norm_evolution ho ε c t).le) h𝓜 hτ hτ1) r
  exact h.trans (le_of_eq (by ring))

/-! ### The case without hopping terms -/

omit [Fintype P] in
theorem energy_zero (g : ℝ) : (0 : FluxHopping E X).energy g = electricEnergy g :=
  funext fun _ ↦ add_zero _

theorem boundedPart_zero (w : P → E → ℤ) (g : ℝ) :
    (0 : FluxHopping E X).boundedPart w g = magneticEnergy w g := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  rw [FluxHopping.boundedPart, add_apply, lp.coeFn_add, Pi.add_apply, FluxHopping.op_apply]
  exact (congrArg _ (Finset.sum_eq_zero fun e _ ↦ zero_mul _)).trans (add_zero _)

omit [Fintype E] in
theorem isLocal_zero : (0 : FluxHopping E X).IsLocal 1 := fun e ↦
  ⟨{e}, by simp, fun e' he' ↦ ⟨by simpa using he', fun x ↦ ⟨rfl, rfl, rfl⟩⟩⟩

/-- The eigenvalues of `A + B` are nonnegative. -/
theorem eigenvalue_nonneg {ψ : ℓ²(X, ℂ)} (h0 : ψ ≠ 0) {ε : ℝ}
    (hε : ∀ x, electricEnergy g x * ψ x + magneticEnergy w g ψ x = ε * ψ x) : 0 ≤ ε := by
  have h := (0 : FluxHopping E X).neg_le_eigenvalue (g := g) (w := w) h0
    (by simpa only [energy_zero, boundedPart_zero] using hε)
  change -((0 : ℝ) + Fintype.card E * 0) ≤ ε at h
  simpa using h

/-- **The error of the product formula, uniformly in the coupling.** Let `ψ_j` be orthonormal
eigenvectors of `A + B` in `ℓ²(X)`, with energies `|ε_j| ≤ 𝓔`, and let
`u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Then `r` steps of length `τ`, `n q τ ≤ 1`, satisfy

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (nq/2) (rτ) τ² (𝓔 + max(1, g²) qN/2) ‖u(0)‖`. -/
theorem norm_strangStep_pow_evolution_sub_le (hg : g ≠ 0) (hw : IsSparse w n q) (hn : 1 ≤ n)
    (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ j x, electricEnergy g x * ψ j x + magneticEnergy w g (ψ j) x =
      ε j * ψ j x) {𝓔 : ℝ} (h𝓔 : 0 ≤ 𝓔) (hε𝓔 : ∀ j, |ε j| ≤ 𝓔) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (electricEnergy g) (magneticEnergy w g) τ ^ r) (evolution ψ ε c 0) -
        evolution ψ ε c (r * τ)‖ ≤
      n * q / 2 * (r * τ) * τ ^ 2 * (𝓔 + max 1 (g ^ 2) * (q * Fintype.card P / 2)) *
        ‖evolution ψ ε c 0‖ := by
  have h := (0 : FluxHopping E X).norm_strangStep_pow_evolution_sub_le isLocal_zero hg hw hn hq ho
    (by simpa only [energy_zero, boundedPart_zero] using hε) h𝓔 hε𝓔 rfl c hτ hτ1 r
  rw [energy_zero, boundedPart_zero] at h
  refine h.trans (le_of_eq ?_)
  change r * τ * τ ^ 2 * (n * q / 2 * (𝓔 + 0 + Fintype.card E * 0 +
    max 1 (g ^ 2) * (q * Fintype.card P / 2)) + (0 * (n * q / 2 + max 1 (g ^ 2) + 0 ^ 2 + 0) +
      ((1 : ℕ) : ℝ) * 0 ^ 2 * (1 + 0 + 0)) * _) * _ = _
  ring

end UniformTrotter

end LGT
