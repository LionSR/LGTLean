/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.ResolvedWeight

/-!
# The Haar integral of `N` entries of a matrix in `SU(N)`

For a finite set `T` with `N` elements and functions `r, q : T → {1, …, N}`, this file proves, for
every `U ∈ SU(N)`,

`∫ ∏_{s ∈ T} V_{r(s) q(s)} dV = (1/N!) ∑_π sign(π) ∏_s U_{r(π s) q(s)} = (1/N!) det (U_{r(s)
q(s')})_{s, s'}`,

with the normalized Haar measure. The middle expression is the projection onto the alternating
tensors, applied to the row indices, so the integral of `V^{⊗N}` is this projection. In particular
`∫ (tr U)^N dU = 1`. This is the determinant case of arXiv:1812.06069, equation `sunintegr_fin`.

*Idea of the proof.* By invariance of the Haar measure the integral is alternating in the row
indices, and the determinant of the matrix `U_{r(s) q(s')}` does not depend on `U` because
`det U = 1`. Repeated indices are included.

## Main results

* `LGT.DualWeights.tensorIntegral_det`, `LGT.DualWeights.determinant_insertion`,
  `LGT.DualWeights.integral_trace_power`
-/

open MeasureTheory Matrix Finset

noncomputable section

namespace LGT.DualWeights

variable {N : ℕ} {T : Type*} [Fintype T] [DecidableEq T]

/-- The coefficient of the permutation `π` in the antisymmetrizer is `sign(π) / n!`. -/
theorem antisymmetrizer_coeff (π : Equiv.Perm T) :
    (antisymmetrizer T).coeff π =
      (Fintype.card (Equiv.Perm T) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) := by
  simp [antisymmetrizer, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The antisymmetrizer applied to the row indices of `∏_i U_{r(i) q(i)}` gives
`det (U_{r(i) q(j)}) / n!`, for `n` factors. -/
theorem antisymmetrizer_det (U : SU N) (r q : T → Fin N) :
    ∑ π : Equiv.Perm T, (antisymmetrizer T).coeff π * ∏ i, entry U (r (π i)) (q i) =
      (Fintype.card (Equiv.Perm T) : ℂ)⁻¹ *
        ((U : Matrix (Fin N) (Fin N) ℂ).submatrix r q).det := by
  simp only [antisymmetrizer_coeff, det_apply', submatrix_apply, entry, mul_assoc, mul_sum]

private theorem tensorIntegral_comp (f g : Fin N → Fin N) (σ : Equiv.Perm (Fin N)) :
    tensorIntegral (f ∘ σ) g = (Equiv.Perm.sign σ : ℂ) * tensorIntegral f g := by
  by_cases h : Function.Surjective f
  · let τ := Equiv.ofBijective f ((Finite.injective_iff_surjective.mpr h).bijective_of_finite)
    change tensorIntegral (τ * σ : Equiv.Perm _) g =
      (Equiv.Perm.sign σ : ℂ) * tensorIntegral (τ : Equiv.Perm _) g
    rw [tensorIntegral_perm, tensorIntegral_perm τ, Equiv.Perm.sign_mul]
    push_cast
    ring
  · rw [tensorIntegral_eq_zero (fun hc ↦ h (fun i ↦ by
        obtain ⟨j, hj⟩ := hc i
        exact ⟨σ j, hj⟩)), tensorIntegral_eq_zero h, mul_zero]

private theorem det_independent (U V : SU N) (f g : Fin N → Fin N) :
    ((U : Matrix (Fin N) (Fin N) ℂ).submatrix f g).det =
      ((V : Matrix (Fin N) (Fin N) ℂ).submatrix f g).det := by
  let I : Matrix (Fin N) (Fin N) ℂ := 1
  have he (W : SU N) :
      ((W : Matrix (Fin N) (Fin N) ℂ).submatrix f g).det =
        (I.submatrix f id).det * (I.submatrix id g).det := by
    have hm : I.submatrix f id * (W : Matrix (Fin N) (Fin N) ℂ) * I.submatrix id g =
        (W : Matrix (Fin N) (Fin N) ℂ).submatrix f g := by
      have h := submatrix_mul_equiv I (W : Matrix (Fin N) (Fin N) ℂ) f
        (Equiv.refl _) id
      have h' := submatrix_mul_equiv (W : Matrix (Fin N) (Fin N) ℂ) I f
        (Equiv.refl _) g
      simpa [I] using (congrArg (· * I.submatrix id g) h).trans (by simpa [I] using h')
    have hd : (W : Matrix (Fin N) (Fin N) ℂ).det = 1 := W.property.2
    rw [← hm, det_mul, det_mul, hd, mul_one]
  rw [he, he]

/-- `∫ ∏_k V_{f(k) g(k)} dV = det (U_{f(i) g(j)}) / N!` for every `U ∈ SU(N)`, with `N` factors
under the integral. -/
theorem tensorIntegral_det (U : SU N) (f g : Fin N → Fin N) :
    tensorIntegral f g = (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ *
      ((U : Matrix (Fin N) (Fin N) ℂ).submatrix f g).det := by
  have h (π : Equiv.Perm (Fin N)) :
      (Equiv.Perm.sign π : ℂ) * tensorIntegral (f ∘ π) g = tensorIntegral f g := by
    rw [tensorIntegral_comp, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hs := sum_congr (s₁ := univ) rfl fun π _ ↦ h π
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  have hn : (Fintype.card (Equiv.Perm (Fin N)) : ℂ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, ← hs]
  simp only [tensorIntegral, ← integral_const_mul]
  rw [← integral_finsetSum (f := fun (π : Equiv.Perm (Fin N)) (V : SU N) ↦
    (Equiv.Perm.sign π : ℂ) * ∏ i, entry V ((f ∘ π) i) (g i)) _ fun _ _ ↦
      integrable_of_continuous (continuous_const.mul
        (continuous_finsetProd _ fun _ _ ↦ continuous_entry _ _))]
  have hv (V : SU N) : ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
      ∏ i, entry V ((f ∘ π) i) (g i) =
        ((U : Matrix (Fin N) (Fin N) ℂ).submatrix f g).det := by
    rw [det_independent U V, det_apply']
    rfl
  simp only [hv, integral_const, probReal_univ, one_smul]

/-- **The integral of `N` entries is the alternating projection**: for a set `T` with `N` elements
and every `U ∈ SU(N)`, applying the antisymmetrizer to the row indices of `∏_s U_{r(s) q(s)}`
gives `∫ ∏_s V_{r(s) q(s)} dV`. -/
theorem determinant_insertion (hT : Fintype.card T = N) (U : SU N) (r q : T → Fin N) :
    ∑ π : Equiv.Perm T, (antisymmetrizer T).coeff π * ∏ s, entry U (r (π s)) (q s) =
      ∫ V, ∏ s, entry V (r s) (q s) ∂haar N := by
  let e := (Fintype.equivFinOfCardEq hT).symm
  rw [antisymmetrizer_det, ← det_submatrix_equiv_self e]
  simp_rw [← Equiv.prod_comp e]
  have h := tensorIntegral_det U (r ∘ e) (q ∘ e)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [Fintype.card_perm, hT]
  exact h.symm

/-- `(tr U)^m` as the sum over `m` colour indices of products of diagonal entries. -/
theorem trace_power (U : SU N) (m : ℕ) :
    tr U ^ m = ∑ f : Fin m → Fin N, ∏ i, entry U (f i) (f i) := by
  rw [← Fintype.prod_sum fun (_ : Fin m) i ↦ entry U i i, prod_const, card_univ, Fintype.card_fin]
  rfl

/-- The Haar mean of `(tr U)^N` over `SU(N)` is `1`. -/
theorem integral_trace_power (N : ℕ) : ∫ U, tr U ^ N ∂haar N = 1 := by
  simp_rw [trace_power]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_of_continuous
    (continuous_finsetProd _ fun _ _ ↦ continuous_entry _ _)]
  change ∑ f : Fin N → Fin N, tensorIntegral f f = 1
  have he : ∑ σ : Equiv.Perm (Fin N), tensorIntegral σ σ =
      ∑ f : Fin N → Fin N, tensorIntegral f f := by
    refine sum_of_injOn (fun σ : Equiv.Perm (Fin N) ↦ (σ : Fin N → Fin N))
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h) (fun _ _ ↦ mem_coe.mpr (mem_univ _)) ?_ ?_
    · intro f _ hf
      refine tensorIntegral_eq_zero (fun h ↦ hf ?_) _
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_surjective.mpr h).bijective_of_finite),
        by simp, rfl⟩
    · intro _ _; rfl
  have hd : ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ).det = 1 := (1 : SU N).property.2
  rw [← he]
  simp only [tensorIntegral_det (1 : SU N), det_submatrix_equiv_self, hd, mul_one, sum_const,
    card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

end LGT.DualWeights
