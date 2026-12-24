/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.EnergyBound

/-!
# The error of the product formula, uniformly in the coupling

Notation of `LGTLean/Reduction/UniformTrotter/FluxShift.lean`: `A = (g²/2) Σ_e x_e²`, unbounded,
and `B = (1/(2g²)) Σ_p (2 - T_p - T_p†)`, of norm of order `N/g²`, on `ℓ²(E → ℤ)`, with at most
`n` loops at a link, at most `q ≥ 2` links in a loop and `N = |P|` loops. Let

`S(τ) = e^{-i τ A / 2} e^{-i τ B} e^{-i τ A / 2}`.

For a combination `u` of eigenvectors of `A + B` with energies at most `𝓔`, and `n q τ ≤ 1`,

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (nq/2) (rτ) τ² (𝓔 + max(1, g²) qN/2) ‖u(0)‖`

(`LGT.UniformTrotter.norm_strangStep_pow_evolution_sub_le`). No power of `1/g` occurs, and the
fluxes are not truncated. The bound by the norms of the nested commutators grows as `1/g²`,
because `[B, [B, A]]` has a norm of this order, and with a truncation of the fluxes at `Λ` the
other nested commutator contributes a power of `Λ`.

The proof uses the translation of the electric energy by the magnetic evolution,
`e^{i s B} A e^{-i s B} = A - i s [A, B] - (s²/2) g² Σ_e J_e²`, which is exact: the coefficients
that remain are `‖g² Σ_e J_e² χ‖ ≤ 2nq ‖B χ‖` and the second differences of `A`, and the energy of
the state bounds both.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.UniformTrotter.exists_secondDifference` — the second differences of the electric energy.
* `LGT.UniformTrotter.norm_strangStep_sub_le_of_energy` — the error of one step.
* `LGT.UniformTrotter.norm_strangStep_pow_evolution_sub_le` — the error of `r` steps.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

variable {E P : Type*} [Fintype E] [Fintype P] {w : P → E → ℤ} {g : ℝ} {n q : ℕ}

/-! ### The magnetic energy as a sum of translations -/

/-- The translations of the magnetic energy, by `w_p` and by `-w_p`. -/
def signedShift (w : P → E → ℤ) : P ⊕ P → E → ℤ :=
  Sum.elim w fun p ↦ -w p

omit [Fintype E] in
theorem isShiftSum_magneticEnergy (w : P → E → ℤ) (g : ℝ) :
    IsShiftSum (magneticEnergy w g) ((Fintype.card P / g ^ 2 : ℝ) : ℂ)
      (fun (_ : P ⊕ P) _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (fun k x ↦ x + signedShift w k) := by
  intro ψ x
  rw [Fintype.sum_sum_type]
  simp only [signedShift, Sum.elim_inl, Sum.elim_inr]
  rw [magneticEnergy, magnetic, smul_apply, sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_add_distrib, smul_eq_mul]
  have h : ∀ p, ((2 - shift (w p) - star (shift (w p))) ψ : ℓ²(E → ℤ, ℂ)) x =
      2 * ψ x - (ψ (x + w p) + ψ (x + -w p)) := fun p ↦ by
    rw [sub_apply, sub_apply, two_apply, star_shift, lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, shift_apply, shift_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_add, ← Finset.mul_sum]
  push_cast
  ring

/-! ### Second differences of the electric energy -/

omit [Fintype P] in
private theorem electricEnergy_sub (x v : E → ℤ) :
    electricEnergy g x - electricEnergy g (x + v) =
      -(g ^ 2 / 2 * (2 * ∑ e, (x e : ℝ) * v e + ∑ e, (v e : ℝ) ^ 2)) := by
  rw [electricEnergy, electricEnergy, ← mul_sub, ← mul_neg, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [Pi.add_apply]
  push_cast
  ring

/-- **The second differences of the electric energy.** Weighted by the coefficients of the
magnetic energy, the squares of the differences of `A` along the translations are bounded on
`ψ` by `17/12 (2nq ‖A ψ‖ + (3/4) g² q² N ‖ψ‖)`. -/
theorem exists_secondDifference (hg : g ≠ 0) (hw : IsSparse w n q) {ψ φ : ℓ²(E → ℤ, ℂ)}
    (h : IsMul (electricEnergy g) ψ φ) :
    ∃ D : ℓ²(E → ℤ, ℂ), (∀ x, ∑ k : P ⊕ P, ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ *
        (electricEnergy g x - electricEnergy g (x + signedShift w k)) ^ 2 *
          ‖ψ (x + signedShift w k)‖ ≤ ‖D x‖) ∧
      ‖D‖ ≤ 17 / 12 * (2 * n * q * ‖φ‖ + 3 / 4 * g ^ 2 * q ^ 2 * Fintype.card P * ‖ψ‖) := by
  have hg2 : 0 < g ^ 2 := by positivity
  set N : ℝ := ((Fintype.card P : ℕ) : ℝ) with hN
  set c : ℝ := ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ with hcdef
  have hc : c = (g ^ 2)⁻¹ / 2 := by
    rw [hcdef, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  set d : (E → ℤ) → P → ℝ := fun x p ↦ ∑ e, (x e : ℝ) * w p e with hd
  set s : P → ℝ := fun p ↦ ∑ e, (w p e : ℝ) ^ 2 with hs
  have hs0 : ∀ p, 0 ≤ s p := fun p ↦ Finset.sum_nonneg fun e _ ↦ by positivity
  have hsq : ∀ p, s p ≤ q := fun p ↦
    (Finset.sum_le_sum fun e _ ↦ hw.sq_le_abs p e).trans (hw.sum_abs_le p)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set G : (E → ℤ) → ℝ := fun x ↦ g ^ 2 * ∑ p, (d x p ^ 2 + (q : ℝ) ^ 2 / 4) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦
    mul_nonneg hg2.le (Finset.sum_nonneg fun p _ ↦ by positivity)
  have hω : ∀ x (p : P), c * (electricEnergy g x - electricEnergy g (x + w p)) ^ 2 +
      c * (electricEnergy g x - electricEnergy g (x + -w p)) ^ 2 =
        g ^ 2 * (d x p ^ 2 + s p ^ 2 / 4) := fun x p ↦ by
    have h1 : ∑ e, (x e : ℝ) * ((-w p) e : ℤ) = -d x p := by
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
      c * (electricEnergy g x - electricEnergy g (x + signedShift w k)) ^ 2 ≤ G x := fun x ↦ by
    simp only [hG]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [signedShift, Sum.elim_inl, Sum.elim_inr]
    rw [hω]
    have := pow_le_pow_left₀ (hs0 p) (hsq p) 2
    exact mul_le_mul_of_nonneg_left (by linarith) hg2.le
  -- the sum of the weights is bounded by the electric energy
  have hGle : ∀ x, G x ≤ 2 * n * q * electricEnergy g x + g ^ 2 * q ^ 2 * N / 4 := fun x ↦ by
    have h1 : ∀ p, d x p ^ 2 ≤ q * ∑ e, |(w p e : ℝ)| * (x e : ℝ) ^ 2 := fun p ↦ by
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun e ↦ (x e : ℝ) * w p e) (f := fun e ↦ |(w p e : ℝ)|)
        (g := fun e ↦ |(w p e : ℝ)| * (x e : ℝ) ^ 2) (fun e _ ↦ abs_nonneg _)
        (fun e _ ↦ by positivity)
        (fun e _ ↦ by rw [mul_pow, ← mul_assoc, abs_mul_abs_self]; exact (by ring_nf; rfl))
      exact h.trans (mul_le_mul_of_nonneg_right (hw.sum_abs_le p)
        (Finset.sum_nonneg fun e _ ↦ by positivity))
    have h2 : ∑ p, d x p ^ 2 ≤ n * q * ∑ e, (x e : ℝ) ^ 2 := by
      calc ∑ p, d x p ^ 2 ≤ ∑ p, q * ∑ e, |(w p e : ℝ)| * (x e : ℝ) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ h1 p
        _ = q * ∑ e, (∑ p, |(w p e : ℝ)|) * (x e : ℝ) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp only [Finset.sum_mul]
        _ ≤ q * ∑ e, (n : ℝ) * (x e : ℝ) ^ 2 := by
            gcongr with e _
            exact hw.sum_abs_le' e
        _ = _ := by rw [← Finset.mul_sum]; ring
    simp only [hG, electricEnergy]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left h2 hg2.le
    linarith
  -- the sum of the weights after a translation
  have hGshift : ∀ y (k : P ⊕ P), G (y - signedShift w k) ≤ 2 * G y + 2 * (g ^ 2 * q ^ 2 * N) :=
    fun y k ↦ by
    have hv : ∀ p', |d (signedShift w k) p'| ≤ q := fun p' ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hw.sum_abs_le p'))
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rcases k with p | p
      · exact hw.abs_le_one' p e
      · simpa [signedShift] using hw.abs_le_one' p e
    have h1 : ∀ p', d (y - signedShift w k) p' ^ 2 ≤ 2 * d y p' ^ 2 + 2 * (q : ℝ) ^ 2 :=
      fun p' ↦ by
      have e1 : d (y - signedShift w k) p' = d y p' - d (signedShift w k) p' := by
        simp only [hd, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [Pi.sub_apply]; push_cast; ring
      have e2 : d (signedShift w k) p' ^ 2 ≤ (q : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv p') 2
      rw [e1]
      nlinarith [sq_nonneg (d y p' + d (signedShift w k) p')]
    calc G (y - signedShift w k)
        ≤ g ^ 2 * ∑ p', (2 * (d y p' ^ 2 + (q : ℝ) ^ 2 / 4) + 2 * (q : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p' _ ↦ ?_) hg2.le
          linarith [h1 p', sq_nonneg (q : ℝ)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          simp only [hG]
          ring
  -- the bound of the norm
  set M : (E → ℤ) → ℝ := fun y ↦
    17 / 12 * (2 * n * q * electricEnergy g y + 3 / 4 * g ^ 2 * q ^ 2 * N) with hM
  have ha0 : ∀ y : E → ℤ, 0 ≤ electricEnergy g y := fun y ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ by positivity)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hM0 : ∀ y, 0 ≤ M y := fun y ↦ by
    have := ha0 y
    positivity
  obtain ⟨D, hD, hDn⟩ := exists_shiftSum_bound (X := E → ℤ) (K := P ⊕ P)
    (σ := fun k ↦ Equiv.addRight (signedShift w k))
    (ω := fun k x ↦ c * (electricEnergy g x - electricEnergy g (x + signedShift w k)) ^ 2)
    (G := G) (M := M) (u := ψ)
    (η := ((17 / 12 : ℝ) : ℂ) • (((2 * n * q : ℝ) : ℂ) • φ +
      ((3 / 4 * g ^ 2 * q ^ 2 * N : ℝ) : ℂ) • ψ))
    (fun k x ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) hsumω (fun y ↦ by
      have h1 : ∀ k : P ⊕ P, c * (electricEnergy g (y - signedShift w k) -
          electricEnergy g (y - signedShift w k + signedShift w k)) ^ 2 =
          c * (electricEnergy g y - electricEnergy g (y + -signedShift w k)) ^ 2 := fun k ↦ by
        rw [sub_add_cancel, ← sub_eq_add_neg, ← neg_sub, neg_sq]
      have h2 : ∑ k : P ⊕ P,
          c * (electricEnergy g y - electricEnergy g (y + -signedShift w k)) ^ 2 =
          ∑ k : P ⊕ P, c * (electricEnergy g y - electricEnergy g (y + signedShift w k)) ^ 2 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
        simp only [signedShift, Sum.elim_inl, Sum.elim_inr, neg_neg]
      have h3 : 0 ≤ 2 * G y + 2 * (g ^ 2 * q ^ 2 * N) := by
        have := hG0 y
        positivity
      simp only [Equiv.addRight_symm, Equiv.coe_addRight, ← sub_eq_add_neg]
      calc ∑ k, G (y - signedShift w k) * (c * (electricEnergy g (y - signedShift w k) -
              electricEnergy g (y - signedShift w k + signedShift w k)) ^ 2)
          ≤ ∑ k, (2 * G y + 2 * (g ^ 2 * q ^ 2 * N)) *
              (c * (electricEnergy g y - electricEnergy g (y + -signedShift w k)) ^ 2) := by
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

/-- A state in the domain of the electric energy has the fluxes `x_e ψ` and `x_e² ψ`. -/
theorem exists_isFlux (hg : g ≠ 0) {ψ φ : ℓ²(E → ℤ, ℂ)} (h : IsMul (electricEnergy g) ψ φ) :
    ∃ η ζ, IsFlux ψ η ζ ∧ φ = ((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hsq : ∀ e (x : E → ℤ), (x e : ℝ) ^ 2 ≤ 2 / g ^ 2 * |electricEnergy g x| := fun e x ↦ by
    have h1 : (x e : ℝ) ^ 2 ≤ ∑ e, (x e : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun e ↦ (x e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ e)
    have h2 : 2 / g ^ 2 * electricEnergy g x = ∑ e, (x e : ℝ) ^ 2 := by
      rw [electricEnergy]
      field_simp
    rw [← h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  choose η hη using fun e ↦ h.exists_of_le (h := fun x : E → ℤ ↦ (x e : ℝ)) (C := 1)
    (C' := 2 / g ^ 2) fun x ↦ by
      have := hsq e x
      nlinarith [sq_abs (x e : ℝ), sq_nonneg (|(x e : ℝ)| - 1)]
  choose ζ hζ using fun e ↦ h.exists_of_le (h := fun x : E → ℤ ↦ (x e : ℝ) ^ 2) (C := 0)
    (C' := 2 / g ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), zero_add]
      exact hsq e x
  have hf : IsFlux ψ η ζ := ⟨hη, fun e x ↦ by
    rw [hζ e x, hη e x]
    push_cast
    ring⟩
  exact ⟨η, ζ, hf, h.unique hf.isMul_electricEnergy⟩

/-- **The error of one step of the product formula, uniformly in the coupling.** Let `u` solve
`u' = -i (A + B) u` in the domain of `A`, with `‖u(t)‖ ≤ ν` and `‖(A + B) u(t)‖ ≤ 𝓔 ‖u(t)‖`. Then,
for `n q τ ≤ 1`,
`‖S(τ) u(t) - u(t + τ)‖ ≤ (nq/2) τ³ (𝓔 + max(1, g²) qN/2) ν`. -/
theorem norm_strangStep_sub_le_of_energy (hg : g ≠ 0) (hw : IsSparse w n q) (hn : 1 ≤ n)
    (hq : 2 ≤ q) {u v : ℝ → ℓ²(E → ℤ, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • (v t + magneticEnergy w g (u t))) t)
    (hv : ∀ t, IsMul (electricEnergy g) (u t) (v t)) {𝓔 ν : ℝ} (h𝓔 : 0 ≤ 𝓔)
    (hE : ∀ t, ‖v t + magneticEnergy w g (u t)‖ ≤ 𝓔 * ‖u t‖) (hν : ∀ t, ‖u t‖ ≤ ν)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1) (t : ℝ) :
    ‖strangStep (electricEnergy g) (magneticEnergy w g) τ (u t) - u (t + τ)‖ ≤
      n * q / 2 * τ ^ 3 * (𝓔 + max 1 (g ^ 2) * (q * Fintype.card P / 2)) * ν := by
  have hg2 : 0 < g ^ 2 := by positivity
  set N : ℝ := ((Fintype.card P : ℕ) : ℝ) with hN
  set B := magneticEnergy w g with hB
  set 𝓜 : ℝ := 𝓔 + max 1 (g ^ 2) * (q * N / 2) with h𝓜
  set m : ℝ := n * q with hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm2 : 2 ≤ m := by nlinarith
  have hqm : (q : ℝ) ≤ m := by nlinarith
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hqN : 0 ≤ q * N / 2 := by positivity
  have h𝓜1 : 𝓔 + q * N / 2 ≤ 𝓜 := by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (g ^ 2)) hqN
    linarith
  have h𝓜2 : g ^ 2 * (q * N / 2) ≤ 𝓜 := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (g ^ 2)) hqN
    linarith
  have h𝓜0 : 0 ≤ 𝓜 := by linarith
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans (hν 0)
  have hsa : IsSelfAdjoint B := isSelfAdjoint_magnetic
  -- the energy bounds each term
  have h𝓜sq : 𝓔 ^ 2 + q * N / 2 ≤ 𝓜 ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h𝓜1 2)
    rcases Nat.eq_zero_or_pos (Fintype.card P) with h0 | h0
    · have : N = 0 := by rw [hN, h0, Nat.cast_zero]
      rw [this]
      simp
    · have h1 : (1 : ℝ) ≤ N := by
        rw [hN]
        exact_mod_cast h0
      have h2 : 1 ≤ q * N / 2 := by nlinarith
      nlinarith [mul_nonneg h𝓔 hqN]
  -- the data along the evolution
  choose η ζ hf hvζ using fun s ↦ exists_isFlux hg (hv s)
  choose D hD hDn using fun s ↦ exists_secondDifference hg hw (hv s)
  have hbd : ∀ s, ‖B (u s)‖ ≤ 𝓜 * ν ∧ ‖commutator w g (u s) (η s)‖ ≤ (m + 1) * (𝓜 * ν) ∧
      ‖D s‖ ≤ 119 / 24 * m * (𝓜 * ν) := fun s ↦ by
    have h1 := (hf s).energy_le hg hw (𝓔 := 𝓔) (by rw [← hvζ]; exact hE s)
    rw [← hvζ] at h1
    have h2 : (𝓔 ^ 2 + q * N / 2) * ‖u s‖ ^ 2 ≤ (𝓜 * ‖u s‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h𝓜sq (by positivity)
    have h3 : 0 ≤ g ^ 2 * ∑ e, (inner ℂ (η s e) (B (η s e))).re :=
      mul_nonneg hg2.le (Finset.sum_nonneg fun e _ ↦
        re_inner_magnetic_nonneg (isCommutingUnitary_shift w) (by positivity) _)
    have hνs : 𝓜 * ‖u s‖ ≤ 𝓜 * ν := mul_le_mul_of_nonneg_left (hν s) h𝓜0
    have h0 : 0 ≤ 𝓜 * ‖u s‖ := by positivity
    have hvs : ‖v s‖ ≤ 𝓜 * ‖u s‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) h0).1 ?_
      have := sq_nonneg ‖B (u s)‖
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans ((sq_le_sq₀ (norm_nonneg _) h0).1 ?_) hνs
      have := sq_nonneg ‖v s‖
      linarith
    · have h4 := norm_commutator_le (ψ := u s) (η := η s) hg hw (a := m * (𝓜 * ‖u s‖))
        (by positivity) (by
          have h5 : g ^ 2 * ∑ e, (inner ℂ (η s e) (magneticEnergy w g (η s e))).re ≤
              (𝓜 * ‖u s‖) ^ 2 := by
            have := sq_nonneg ‖v s‖
            have := sq_nonneg ‖B (u s)‖
            linarith
          calc 2 * n * q * (g ^ 2 * ∑ e, (inner ℂ (η s e) (magneticEnergy w g (η s e))).re)
              ≤ 2 * n * q * (𝓜 * ‖u s‖) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
            _ = 2 * m * (𝓜 * ‖u s‖) ^ 2 := by rw [hm]; ring
            _ ≤ m * m * (𝓜 * ‖u s‖) ^ 2 := by gcongr
            _ = _ := by ring)
      have h6 : q * N / 2 * ‖u s‖ ≤ 𝓜 * ‖u s‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      calc _ ≤ m * (𝓜 * ‖u s‖) + q * N / 2 * ‖u s‖ := h4
        _ ≤ (m + 1) * (𝓜 * ‖u s‖) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hνs (by positivity)
    · refine (hDn s).trans ?_
      have h4 : 3 / 4 * g ^ 2 * q ^ 2 * N * ‖u s‖ ≤ 3 / 2 * m * (𝓜 * ‖u s‖) := by
        calc 3 / 4 * g ^ 2 * q ^ 2 * N * ‖u s‖ =
              3 / 2 * q * (g ^ 2 * (q * N / 2)) * ‖u s‖ := by ring
          _ ≤ 3 / 2 * m * 𝓜 * ‖u s‖ := by gcongr
          _ = _ := by ring
      have h5 : 2 * n * q * ‖v s‖ ≤ 2 * m * (𝓜 * ‖u s‖) := by
        calc 2 * n * q * ‖v s‖ = 2 * m * ‖v s‖ := by rw [hm]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hvs (by positivity)
      calc _ ≤ 17 / 12 * (2 * m * (𝓜 * ‖u s‖) + 3 / 2 * m * (𝓜 * ‖u s‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            linarith
        _ = 119 / 24 * m * (𝓜 * ‖u s‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hνs (by positivity)
  -- one step, starting at `t`
  set K : ℝ := 𝓜 * ν with hK
  have hK0 : 0 ≤ K := by positivity
  have hstep := norm_strangStep_sub_le (f := electricEnergy g) hsa
    (u := fun s ↦ u (t + s)) (v := fun s ↦ v (t + s))
    (fun s ↦ (hu (t + s)).comp_const_add t s) (fun s ↦ hv _) hτ
    (z := fun s ↦ -(Complex.I * s) • commutator w g
        (phase (electricEnergy g) (s / 2) (u (t + (τ - s))))
        (fun e ↦ phase (electricEnergy g) (s / 2) (η (t + (τ - s)) e)) -
      ((s ^ 2 / 2 : ℝ) : ℂ) • ((g ^ 2 : ℝ) : ℂ) • ∑ e, fluxCurrent w g e (fluxCurrent w g e
        (phase (electricEnergy g) (s / 2) (u (t + (τ - s))))))
    (fun s _ _ ↦ by
      have h := ((hf (t + (τ - s))).phase_apply (electricEnergy g) (s / 2)).expI_apply (w := w)
        (g := g) s
      rwa [← map_sum, ← map_smul, ← hvζ] at h)
    (b := fun s ↦ 119 / 24 * m * K / 24 * s ^ 3 + m / 2 * (K / 3 * s ^ 3 +
      (m + 1) * K / 8 * s ^ 4 + 119 / 24 * m * K / 40 * s ^ 5))
    (b' := fun s ↦ (s / 2) ^ 2 / 2 * (119 / 24 * m * K) + s ^ 2 / 4 * (2 * m *
      (K + s / 2 * ((m + 1) * K) + (s / 2) ^ 2 / 2 * (119 / 24 * m * K))))
    (by simp) (fun s ↦ by
      have h3 := (hasDerivAt_pow 3 s).const_mul (119 / 24 * m * K / 24)
      have h3' := (hasDerivAt_pow 3 s).const_mul (K / 3)
      have h4 := (hasDerivAt_pow 4 s).const_mul ((m + 1) * K / 8)
      have h5 := (hasDerivAt_pow 5 s).const_mul (119 / 24 * m * K / 40)
      refine (h3.add (((h3'.add h4).add h5).const_mul (m / 2))).congr_deriv ?_
      push_cast
      ring)
    (fun s hs0 _ ↦ by
      obtain ⟨hB1, hC1, hD1⟩ := hbd (t + (τ - s))
      have hη := ((hf (t + (τ - s))).phase_apply (electricEnergy g) (s / 2)).isMul_magneticEnergy
        (w := w) (g := g)
      rw [← map_sum, ← map_smul, ← hvζ] at hη
      have hη0 := (hf (t + (τ - s))).isMul_magneticEnergy (w := w) (g := g)
      rw [← hvζ] at hη0
      have h1 := (isShiftSum_magneticEnergy w g).norm_bracket_le (hD (t + (τ - s))) (s / 2)
        (hv _) hη
      have h2 := (isShiftSum_magneticEnergy w g).norm_apply_phase_le (h := s / 2) (hD (t + (τ - s)))
        (by positivity) (hv _) hη0
      have h3 := norm_sum_fluxCurrent_sq_le hg hw
        (phase (electricEnergy g) (s / 2) (u (t + (τ - s))))
      set χ := phase (electricEnergy g) (s / 2) (u (t + (τ - s))) with hχ
      set R := ((g ^ 2 : ℝ) : ℂ) • ∑ e, fluxCurrent w g e (fluxCurrent w g e χ) with hR
      set C := commutator w g χ fun e ↦ phase (electricEnergy g) (s / 2) (η (t + (τ - s)) e)
        with hC
      have hsplit : -Complex.I • B χ +
          Complex.I • phase (electricEnergy g) (s / 2) (B (u (t + (τ - s)))) -
            (Complex.I / 2) • (-(Complex.I * s) • C - ((s ^ 2 / 2 : ℝ) : ℂ) • R) =
          (-Complex.I • B χ + Complex.I • phase (electricEnergy g) (s / 2)
            (B (u (t + (τ - s)))) - ((s / 2 : ℝ) : ℂ) • C) +
              (Complex.I * ((s ^ 2 / 4 : ℝ) : ℂ)) • R := by
        have hI : Complex.I / 2 * -(Complex.I * s) = ((s / 2 : ℝ) : ℂ) := by
          push_cast
          linear_combination (-(s : ℂ) / 2) * Complex.I_mul_I
        rw [smul_sub, smul_smul, smul_smul, hI]
        push_cast
        module
      have hRn : ‖(Complex.I * ((s ^ 2 / 4 : ℝ) : ℂ)) • R‖ = s ^ 2 / 4 * ‖R‖ := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [hRn]
      refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left hD1 (by positivity)))
        (mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity))
      calc 2 * n * q * ‖B χ‖ = 2 * m * ‖B χ‖ := by rw [hm]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          gcongr)
  rw [add_zero] at hstep
  refine hstep.trans ?_
  have hτ2 : τ ≤ 1 / 2 := by nlinarith
  have hA : 0 ≤ m * K * τ ^ 3 := by positivity
  have h1 : (m + 1) * τ ≤ 3 / 2 := by nlinarith
  have h2 : m * τ * τ ≤ 1 / 2 := by nlinarith
  calc _ = m * K * τ ^ 3 * (119 / 576 + 1 / 6 + (m + 1) * τ / 16 +
          119 / 1920 * (m * τ * τ)) := by ring
    _ ≤ m * K * τ ^ 3 * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hA
    _ = _ := by rw [hK]; ring

/-- The eigenvalues of `A + B` are nonnegative. -/
theorem eigenvalue_nonneg {ψ : ℓ²(E → ℤ, ℂ)} (h0 : ψ ≠ 0) {ε : ℝ}
    (hε : ∀ x, electricEnergy g x * ψ x + magneticEnergy w g ψ x = ε * ψ x) : 0 ≤ ε := by
  have hv : IsMul (electricEnergy g) ψ ((ε : ℂ) • ψ - magneticEnergy w g ψ) := fun x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hε x]
    ring
  have h1 : 0 ≤ (inner ℂ ψ ((ε : ℂ) • ψ - magneticEnergy w g ψ)).re := by
    rw [lp.inner_eq_tsum]
    have : ∀ x, inner ℂ (ψ x) (((ε : ℂ) • ψ - magneticEnergy w g ψ : ℓ²(E → ℤ, ℂ)) x) =
        ((electricEnergy g x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      rw [hv x, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
      push_cast
      ring
    simp only [this]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    exact tsum_nonneg fun x ↦ mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun e _ ↦ sq_nonneg _)) (by positivity)
  have h2 : 0 ≤ (inner ℂ ψ (magneticEnergy w g ψ)).re :=
    re_inner_magnetic_nonneg (isCommutingUnitary_shift w) (by positivity) ψ
  rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K] at h1
  have h3 : (((‖ψ‖ : ℝ) : ℂ) ^ 2).re = ‖ψ‖ ^ 2 := by norm_cast
  have h4 : 0 ≤ ε * ‖ψ‖ ^ 2 := by
    rw [← h3]
    exact h2.trans (sub_nonneg.1 h1)
  exact nonneg_of_mul_nonneg_left h4 (by have := norm_pos_iff.2 h0; positivity)

/-- **The error of the product formula, uniformly in the coupling.** Let `ψ_j` be orthonormal
eigenvectors of `A + B` in `ℓ²(E → ℤ)`, with energies `|ε_j| ≤ 𝓔`, and let
`u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Then `r` steps of length `τ`, `n q τ ≤ 1`, satisfy

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (nq/2) (rτ) τ² (𝓔 + max(1, g²) qN/2) ‖u(0)‖`. -/
theorem norm_strangStep_pow_evolution_sub_le (hg : g ≠ 0) (hw : IsSparse w n q) (hn : 1 ≤ n)
    (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(E → ℤ, ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ j x, electricEnergy g x * ψ j x + magneticEnergy w g (ψ j) x =
      ε j * ψ j x) {𝓔 : ℝ} (h𝓔 : 0 ≤ 𝓔) (hε𝓔 : ∀ j, |ε j| ≤ 𝓔) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (electricEnergy g) (magneticEnergy w g) τ ^ r) (evolution ψ ε c 0) -
        evolution ψ ε c (r * τ)‖ ≤
      n * q / 2 * (r * τ) * τ ^ 2 * (𝓔 + max 1 (g ^ 2) * (q * Fintype.card P / 2)) *
        ‖evolution ψ ε c 0‖ := by
  have hsolve := linear_evolution (ε := ε) (ψ := ψ)
    (A := fun χ x ↦ electricEnergy g x * χ x + magneticEnergy w g χ x) (fun c x ↦ by
      simp only [map_sum, map_smul, sum_smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring) hε c
  have hv : ∀ t, evolution ψ ε (fun j ↦ ε j * c j) t =
      (evolution ψ ε (fun j ↦ ε j * c j) t - magneticEnergy w g (evolution ψ ε c t)) +
        magneticEnergy w g (evolution ψ ε c t) := fun t ↦ (sub_add_cancel _ _).symm
  have hnorm : ∀ t, ‖evolution ψ ε (fun j ↦ ε j * c j) t‖ ≤ 𝓔 * ‖evolution ψ ε c t‖ := fun t ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, evolution, evolution, norm_sq_sum_smul ho, norm_sq_sum_smul ho, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hε𝓔 j) 2) (by positivity)
  have h := norm_strangStep_pow_sub_le (f := electricEnergy g) (B := magneticEnergy w g)
    isSelfAdjoint_magnetic (norm_strangStep_sub_le_of_energy hg hw hn hq (u := evolution ψ ε c)
      (v := fun t ↦ evolution ψ ε (fun j ↦ ε j * c j) t - magneticEnergy w g (evolution ψ ε c t))
      (fun t ↦ by
        rw [← hv]
        exact hasDerivAt_evolution ψ ε c t)
      (fun t x ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, hsolve]
        ring) h𝓔 (fun t ↦ by
        rw [← hv]
        exact hnorm t) (fun t ↦ (norm_evolution ho ε c t).le) hτ hτ1) r
  exact h.trans (le_of_eq (by ring))

end UniformTrotter

end LGT
