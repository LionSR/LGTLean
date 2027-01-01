/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Ampliation
import LGTLean.Net.DensityExpectation
import LGTLean.Net.Leakage.Generator
import LGTLean.Net.SectorEntropy
import LGTLean.Net.ThermalFamily

/-!
# The mutual information of a Gibbs state without a cutoff

Let a system be cut into two parts with the configurations `X` and `Y`, any sets, so that the
Hilbert space is `ℓ²(X × Y)`. Let `H = u + T` with a function `u(x, y) = u_X(x) + u_Y(y) ≥ 0`, not
bounded, and `T = S_X ⊗ 1 + 1 ⊗ S_Y + C` with bounded self-adjoint `S_X`, `S_Y`, `C`. Let
`ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` be the Gibbs state at the inverse temperature `β`, given by an orthonormal
basis of eigenvectors `ψ_k` of `H` (`LGT.IsThermalFamily`).

**The thermal area law** (`LGT.IsThermalFamily.marginalEntropy_add_le`):

`S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2 β ‖C‖` in `[0, ∞]`.

So the mutual information between the two parts is at most `2 β ‖C‖`, if `S(ρ)` is finite, and only
the terms that act on both sides of the cut enter. For bounded interactions this is
`eq:QthermalArea` of arXiv:0704.3906v2 (`MIPRL.tex`, lines 248–270), by the same argument.

*Proof.* The variational principle with the trial state `ρ_X ⊗ ρ_Y`, whose eigenvectors are the
products of those of the marginals. The mean values of `u`, `S_X ⊗ 1` and `1 ⊗ S_Y` in this state
are those in `ρ`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-! ### Products of vectors -/

section Tensor

variable {X Y Z : Type*} (e : Z ≃ Y × X)

/-- **The product** `(v ⊗ u)(y, x) = v(y) u(x)` of two square-summable functions. -/
def tensorL2 (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) : ℓ²(Z, ℂ) :=
  ⟨fun z ↦ v (e z).1 * u (e z).2, memℓp_two_of_summable (by
    have h1 : Summable fun q : Y × X ↦ ‖v q.1‖ ^ 2 * ‖u q.2‖ ^ 2 :=
      Summable.mul_of_nonneg (f := fun y ↦ ‖v y‖ ^ 2) (g := fun x ↦ ‖u x‖ ^ 2)
        (LGT.FluxTail.summable_norm_sq v) (LGT.FluxTail.summable_norm_sq u)
        (fun _ ↦ sq_nonneg _)
        fun _ ↦ sq_nonneg _
    exact ((e.summable_iff).2 h1).congr fun z ↦ by simp [mul_pow])⟩

theorem tensorL2_apply (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) (z : Z) :
    tensorL2 e v u z = v (e z).1 * u (e z).2 := rfl

theorem sliceL2_tensorL2 (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) (y : Y) :
    sliceL2 e y (tensorL2 e v u) = v y • u := by
  ext x
  rw [sliceL2_apply, tensorL2_apply, e.apply_symm_apply]
  rfl

theorem sliceL2_tensorL2_swap (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) (x : X) :
    sliceL2 (e.trans (Equiv.prodComm Y X)) x (tensorL2 e v u) = u x • v := by
  ext y
  rw [sliceL2_apply, tensorL2_apply]
  simp [mul_comm]

theorem inner_tensorL2 (v v' : ℓ²(Y, ℂ)) (u u' : ℓ²(X, ℂ)) :
    ⟪tensorL2 e v u, tensorL2 e v' u'⟫_ℂ = ⟪v, v'⟫_ℂ * ⟪u, u'⟫_ℂ := by
  refine (hasSum_inner_sliceL2 e _ _).unique ?_
  refine ((lp.hasSum_inner (𝕜 := ℂ) v v').mul_right ⟪u, u'⟫_ℂ).congr_fun fun y ↦ ?_
  rw [sliceL2_tensorL2, sliceL2_tensorL2, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

theorem orthonormal_tensorL2 {ι ι' : Type*} {v : ι → ℓ²(Y, ℂ)} {u : ι' → ℓ²(X, ℂ)}
    (hv : Orthonormal ℂ v) (hu : Orthonormal ℂ u) :
    Orthonormal ℂ fun q : ι × ι' ↦ tensorL2 e (v q.1) (u q.2) := by
  classical
  rw [orthonormal_iff_ite] at hv hu ⊢
  rintro ⟨i, i'⟩ ⟨j, j'⟩
  rw [inner_tensorL2, hv, hu]
  by_cases h1 : i = j <;> by_cases h2 : i' = j' <;> simp [h1, h2]

/-- The expectation value of an operator on one factor in a product. -/
theorem inner_tensorL2_ampliation (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) :
    ⟪tensorL2 e v u, ampliation e O (tensorL2 e v u)⟫_ℂ = ⟪v, v⟫_ℂ * ⟪u, O u⟫_ℂ := by
  refine (hasSum_inner_sliceL2 e _ _).unique ?_
  refine ((lp.hasSum_inner (𝕜 := ℂ) v v).mul_right ⟪u, O u⟫_ℂ).congr_fun fun y ↦ ?_
  rw [sliceL2_ampliation, sliceL2_tensorL2, map_smul, inner_smul_left, inner_smul_right,
    RCLike.inner_apply]
  ring

end Tensor

/-! ### The marginals of a mixed state -/

section Marginal

variable {X Y Z η : Type*} (e : Z ≃ Y × X) (ψ : η → ℓ²(Z, ℂ)) (p : η → ℝ)

/-- **The marginal on `X`** of the state `∑_k p_k |ψ_k⟩⟨ψ_k|` on `ℓ²(Y × X)`, as the family of the
vectors `√p_k ψ_k(y, ·)`. Its density operator is the partial trace of the state over `ℓ²(Y)`. -/
def marginalFamily (q : Y × η) : ℓ²(X, ℂ) := ((√(p q.2) : ℝ) : ℂ) • sliceL2 e q.1 (ψ q.2)

/-- **The entropy of the marginal on `X`**, in `[0, ∞]`. -/
def marginalEntropy : ℝ≥0∞ :=
  SiteEntropy.entanglementEntropy fun x (q : Y × η) ↦ marginalFamily e ψ p q x

variable {ψ p} (hp : ∀ k, 0 ≤ p k)

include hp

theorem inner_marginalFamily (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (q : Y × η) :
    ⟪marginalFamily e ψ p q, O (marginalFamily e ψ p q)⟫_ℂ =
      (p q.2 : ℂ) * ⟪sliceL2 e q.1 (ψ q.2), sliceL2 e q.1 (ampliation e O (ψ q.2))⟫_ℂ := by
  rw [marginalFamily, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hp _), sliceL2_ampliation]

theorem norm_sq_marginalFamily (q : Y × η) :
    ‖marginalFamily e ψ p q‖ ^ 2 = p q.2 * ‖sliceL2 e q.1 (ψ q.2)‖ ^ 2 := by
  rw [marginalFamily, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp _)]

variable (hψ : ∀ k, ‖ψ k‖ = 1) (hp1 : HasSum p 1)

include hψ hp1

/-- The marginal has the trace one. -/
theorem hasSum_norm_sq_marginalFamily :
    HasSum (fun q ↦ ‖marginalFamily e ψ p q‖ ^ 2) 1 := by
  have h1 : ∀ k, HasSum (fun y ↦ p k * ‖sliceL2 e y (ψ k)‖ ^ 2) (p k) := fun k ↦ by
    have h2 := (hasSum_norm_sliceL2_sq e (ψ k)).mul_left (p k)
    rwa [hψ, one_pow, mul_one] at h2
  have h3 : Summable fun q : η × Y ↦ p q.1 * ‖sliceL2 e q.2 (ψ q.1)‖ ^ 2 :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (hp _) (sq_nonneg _)).2
      ⟨fun k ↦ (h1 k).summable, hp1.summable.congr fun k ↦ ((h1 k).tsum_eq).symm⟩
  have h4 := h3.hasSum.prod_fiberwise h1
  have h5 := h3.hasSum
  rw [h4.unique hp1] at h5
  exact ((Equiv.prodComm Y η).hasSum_iff.2 h5).congr_fun fun q ↦ norm_sq_marginalFamily e hp q

/-- **The expectation value of an operator on `X`** in the marginal is that in the state. -/
theorem hasSum_inner_marginalFamily (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, ampliation e O (ψ k)⟫_ℂ)
      (∑' q, ⟪marginalFamily e ψ p q, O (marginalFamily e ψ p q)⟫_ℂ) := by
  have h1 := summable_inner_of_summable (hasSum_norm_sq_marginalFamily e hp hψ hp1).summable O
  have h2 := (Equiv.prodComm η Y).hasSum_iff.2 h1.hasSum
  refine h2.prod_fiberwise fun k ↦ ?_
  refine ((hasSum_inner_sliceL2 e (ψ k) (ampliation e O (ψ k))).mul_left (p k : ℂ)).congr_fun
    fun y ↦ ?_
  exact inner_marginalFamily e hp O (y, k)

omit hψ hp1 in
/-- **The mean of a function of `X`** in the marginal is that in the state. -/
theorem tsum_potential_marginalFamily {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑' x, ENNReal.ofReal (w x) * ∑' q, ENNReal.ofReal (‖marginalFamily e ψ p q x‖ ^ 2) =
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun z ↦ w (e z).2) (ψ k) := by
  have h1 : ∀ x (q : Y × η), ENNReal.ofReal (‖marginalFamily e ψ p q x‖ ^ 2) =
      ENNReal.ofReal (p q.2) * ENNReal.ofReal (‖ψ q.2 (e.symm (q.1, x))‖ ^ 2) := fun x q ↦ by
    rw [← ENNReal.ofReal_mul (hp _)]
    congr 1
    change ‖((√(p q.2) : ℝ) : ℂ) * ψ q.2 (e.symm (q.1, x))‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp _)]
  have h2 : ∀ k, potentialEnergy (fun z ↦ w (e z).2) (ψ k) =
      ∑' x, ∑' y, ENNReal.ofReal (w x) * ENNReal.ofReal (‖ψ k (e.symm (y, x))‖ ^ 2) := fun k ↦ by
    rw [potentialEnergy, ← e.symm.tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun x ↦ tsum_congr fun y ↦ ?_
    rw [e.apply_symm_apply, ENNReal.ofReal_mul (hw x)]
  simp only [h1, h2, tsum_prod', ← ENNReal.tsum_mul_left]
  calc _ = ∑' x, ∑' k, ∑' y, ENNReal.ofReal (w x) * (ENNReal.ofReal (p k) *
        ENNReal.ofReal (‖ψ k (e.symm (y, x))‖ ^ 2)) := tsum_congr fun x ↦ tsum_comm
    _ = _ := tsum_comm.trans (tsum_congr fun k ↦ tsum_congr fun x ↦ tsum_congr fun y ↦
        mul_left_comm _ _ _)

end Marginal

/-- **The mean of a function in the eigenvectors of a density operator** is that in the family of
vectors. -/
theorem IsEigenfamily.tsum_potential {X Q ι : Type*} {χ : Q → ℓ²(X, ℂ)} {u : ι → ℓ²(X, ℂ)}
    {a : ι → ℝ} (hu : IsEigenfamily χ u a) (hχ : Summable fun q ↦ ‖χ q‖ ^ 2) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    ∑' i, ENNReal.ofReal (a i) * potentialEnergy w (u i) =
      ∑' x, ENNReal.ofReal (w x) * ∑' q, ENNReal.ofReal (‖χ q x‖ ^ 2) := by
  have h1 : ∀ x, ∑' q, ENNReal.ofReal (‖χ q x‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖u i x‖ ^ 2) * ENNReal.ofReal (a i) := fun x ↦ by
    have h2 := hasSum_sq_norm_inner hχ (ketL2 x)
    have h3 := hu.hasSum_mul_sq_norm_inner (ketL2 x)
    simp only [← inner_conj_symm _ (ketL2 x), inner_ketL2, Complex.norm_conj] at h2 h3
    simp only [← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h2.summable, h2.tsum_eq,
      ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (sq_nonneg _) (hu.pos i).le) h3.summable,
      h3.tsum_eq]
  simp only [h1, potentialEnergy, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_mul (hw x)]
  ring

theorem tsum_ofReal_eq_one {κ : Type*} {c : κ → ℝ} (hc : ∀ i, 0 ≤ c i) (hc1 : HasSum c 1) :
    ∑' i, ENNReal.ofReal (c i) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hc hc1.summable, hc1.tsum_eq, ENNReal.ofReal_one]

/-- The mean of a bounded operator in a mixture of unit vectors. -/
theorem exists_hasSum_inner_le {κ 𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (C : 𝓗 →L[ℂ] 𝓗) {c : κ → ℝ} {χ : κ → 𝓗} (hc : ∀ i, 0 ≤ c i) (hc1 : HasSum c 1)
    (hχ : ∀ i, ‖χ i‖ = 1) :
    ∃ t : ℂ, HasSum (fun i ↦ (c i : ℂ) * ⟪χ i, C (χ i)⟫_ℂ) t ∧ |t.re| ≤ ‖C‖ := by
  have h1 : ∀ i, ‖(c i : ℂ) * ⟪χ i, C (χ i)⟫_ℂ‖ ≤ c i * ‖C‖ := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (hc i)
    rw [hχ, one_mul]
    simpa [hχ i] using C.le_opNorm (χ i)
  have h2 := hc1.mul_right ‖C‖
  rw [one_mul] at h2
  have h3 : Summable fun i ↦ (c i : ℂ) * ⟪χ i, C (χ i)⟫_ℂ :=
    Summable.of_norm_bounded h2.summable h1
  exact ⟨_, h3.hasSum, (Complex.abs_re_le_norm _).trans (h3.hasSum.norm_le_of_bounded h2 h1)⟩

/-- The entropy of a product of probabilities. -/
theorem tsum_negMulLog_mul {ι ι' : Type*} {a : ι → ℝ} {b : ι' → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (ha1 : HasSum a 1) (hb1 : HasSum b 1) :
    ∑' q : ι × ι', ENNReal.ofReal (Real.negMulLog (a q.1 * b q.2)) =
      ∑' i, ENNReal.ofReal (Real.negMulLog (a i)) +
        ∑' j, ENNReal.ofReal (Real.negMulLog (b j)) := by
  have hηa : ∀ i, 0 ≤ Real.negMulLog (a i) := fun i ↦ Real.negMulLog_nonneg (ha i)
    (by simpa using sum_le_hasSum {i} (fun j _ ↦ ha j) ha1)
  have hηb : ∀ i, 0 ≤ Real.negMulLog (b i) := fun i ↦ Real.negMulLog_nonneg (hb i)
    (by simpa using sum_le_hasSum {i} (fun j _ ↦ hb j) hb1)
  simp only [Real.negMulLog_mul, ENNReal.ofReal_add (mul_nonneg (hb _) (hηa _))
    (mul_nonneg (ha _) (hηb _)), ENNReal.ofReal_mul (hb _), ENNReal.ofReal_mul (ha _),
    tsum_prod', tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    tsum_ofReal_eq_one hb hb1, tsum_ofReal_eq_one ha ha1, one_mul]

/-- The mean of a sum of three bounded operators in a mixture. -/
theorem hasSum_re_inner_add {κ 𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {A B C : 𝓗 →L[ℂ] 𝓗} {c : κ → ℝ} {χ : κ → 𝓗} {tA tB tC : ℂ}
    (hA : HasSum (fun i ↦ (c i : ℂ) * ⟪χ i, A (χ i)⟫_ℂ) tA)
    (hB : HasSum (fun i ↦ (c i : ℂ) * ⟪χ i, B (χ i)⟫_ℂ) tB)
    (hC : HasSum (fun i ↦ (c i : ℂ) * ⟪χ i, C (χ i)⟫_ℂ) tC) :
    HasSum (fun i ↦ c i * (⟪χ i, (A + B + C) (χ i)⟫_ℂ).re) (tA + tB + tC).re := by
  refine (Complex.hasSum_re ((hA.add hB).add hC)).congr_fun fun k ↦ ?_
  rw [← Complex.re_ofReal_mul, add_apply, add_apply, inner_add_right, inner_add_right, mul_add,
    mul_add]

/-- The mean of a function of one factor in a product with a unit vector. -/
theorem potentialEnergy_tensorL2 {X Y Z : Type*} (e : Z ≃ Y × X) {w : X → ℝ}
    {v : ℓ²(Y, ℂ)} (hv : ‖v‖ = 1) (u : ℓ²(X, ℂ)) :
    potentialEnergy (fun z ↦ w (e z).2) (tensorL2 e v u) = potentialEnergy w u := by
  rw [potentialEnergy, ← e.symm.tsum_eq, tsum_prod']
  have h1 : ∀ y, ∑' x, ENNReal.ofReal (w (e (e.symm (y, x))).2 *
      ‖tensorL2 e v u (e.symm (y, x))‖ ^ 2) = ENNReal.ofReal (‖v y‖ ^ 2) * potentialEnergy w u :=
    fun y ↦ by
      rw [potentialEnergy, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), tensorL2_apply, e.apply_symm_apply, norm_mul]
      congr 1
      ring
  rw [tsum_congr h1, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ sq_nonneg _) (LGT.FluxTail.summable_norm_sq v),
      (LGT.FluxTail.hasSum_norm_sq _).tsum_eq, hv, one_pow,
    ENNReal.ofReal_one, one_mul]

theorem tensorL2_swap {X Y Z : Type*} (e : Z ≃ Y × X) (v : ℓ²(Y, ℂ)) (u : ℓ²(X, ℂ)) :
    tensorL2 e v u = tensorL2 (e.trans (Equiv.prodComm Y X)) u v := by
  ext z
  exact mul_comm _ _

set_option maxHeartbeats 400000 in
-- Evaluation of the mixture compares the two orders of the tensor product sums.
/-- The mean of an operator on one factor in a mixture of products. -/
theorem hasSum_inner_tensorL2 {X Y Z ι ι' : Type*} (e : Z ≃ Y × X) {b : ι' → ℝ} {a : ι → ℝ}
    {w : ι' → ℓ²(Y, ℂ)} {v : ι → ℓ²(X, ℂ)} (hb1 : HasSum b 1) (hw : ∀ i, ‖w i‖ = 1)
    {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {t : ℂ}
    (ht : HasSum (fun i ↦ (a i : ℂ) * ⟪v i, O (v i)⟫_ℂ) t) :
    HasSum (fun q : ι' × ι ↦ ((b q.1 * a q.2 : ℝ) : ℂ) *
      ⟪tensorL2 e (w q.1) (v q.2), ampliation e O (tensorL2 e (w q.1) (v q.2))⟫_ℂ) t := by
  have h0 : HasSum (fun i ↦ (b i : ℂ)) 1 := by
    have h1 := Complex.hasSum_ofReal.2 hb1
    rwa [Complex.ofReal_one] at h1
  set f : ι → ℂ := fun i ↦ (a i : ℂ) * ⟪v i, O (v i)⟫_ℂ with hf
  have h1 : HasSum (fun q : ι' × ι ↦ (b q.1 : ℂ) * f q.2) (1 * t) :=
    h0.mul ht (summable_mul_of_summable_norm (f := fun i ↦ (b i : ℂ)) (g := f)
      h0.summable.norm ht.summable.norm)
  rw [one_mul] at h1
  refine h1.congr_fun fun q ↦ ?_
  have h2 : ⟪w q.1, w q.1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw]
    simp
  rw [inner_tensorL2_ampliation, h2, one_mul, Complex.ofReal_mul, mul_assoc]

/-! ### The thermal area law -/

section AreaLaw

variable {X Y Z η : Type*} (e : Z ≃ Y × X) {uX : X → ℝ} {uY : Y → ℝ}
  {SX : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {SY : ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ)} {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ} {z : ℝ}

/-- **The thermal area law for the mutual information, without a cutoff.** Let `ρ` be the Gibbs
state of `H = u_X + u_Y + S_X ⊗ 1 + 1 ⊗ S_Y + C` at the inverse temperature `β > 0`, where
`u_X, u_Y ≥ 0` are functions on the two parts, not bounded, and the operators are bounded. Then
`S(ρ_X) + S(ρ_Y) ≤ S(ρ) + 2 β ‖C‖`. -/
theorem IsThermalFamily.marginalEntropy_add_le
    (h : IsThermalFamily (fun z ↦ uX (e z).2 + uY (e z).1)
      (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C) β ψ lam p z)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (hX : ∀ x, 0 ≤ uX x)
    (hY : ∀ y, 0 ≤ uY y)
    (hT : IsSelfAdjoint (ampliation e SX + ampliation (e.trans (Equiv.prodComm Y X)) SY + C))
    (hβ : 0 < β) :
    marginalEntropy e ψ p + marginalEntropy (e.trans (Equiv.prodComm Y X)) ψ p ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) + ENNReal.ofReal (2 * β * ‖C‖) := by
  set e' := e.trans (Equiv.prodComm Y X) with he'
  have hp0 := fun k ↦ (h.weight_pos k).le
  have hψ1 := h.orthonormal.1
  -- the spectral decompositions of the marginals
  have hX1 := hasSum_norm_sq_marginalFamily e hp0 hψ1 h.hasSum
  have hY1 := hasSum_norm_sq_marginalFamily e' hp0 hψ1 h.hasSum
  obtain ⟨ι, v, a, ha⟩ := exists_isEigenfamily hX1.summable
  obtain ⟨ι', w, b, hb⟩ := exists_isEigenfamily hY1.summable
  have ha1 := ha.hasSum_eigenvalues hX1
  have hb1 := hb.hasSum_eigenvalues hY1
  have ha0 := fun i ↦ (ha.pos i).le
  have hb0 := fun i ↦ (hb.pos i).le
  -- the trial state
  set φ : ι' × ι → ℓ²(Z, ℂ) := fun q ↦ tensorL2 e (w q.1) (v q.2) with hφ
  have hφo : Orthonormal ℂ φ := orthonormal_tensorL2 e hb.orthonormal ha.orthonormal
  have hq1 : HasSum (fun q : ι' × ι ↦ b q.1 * a q.2) 1 := by
    have h1 := hb1.mul ha1 (hb1.summable.mul_of_nonneg ha1.summable hb0 ha0)
    rwa [one_mul] at h1
  -- the mean of the potential
  have hadd : ∀ χ : ℓ²(Z, ℂ), potentialEnergy (fun z ↦ uX (e z).2 + uY (e z).1) χ =
      potentialEnergy (fun z ↦ uX (e z).2) χ + potentialEnergy (fun z ↦ uY (e z).1) χ := fun χ ↦ by
    simp only [potentialEnergy]
    rw [← tsum_add]
    refine tsum_congr fun z ↦ ?_
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hX _) (sq_nonneg _))
      (mul_nonneg (hY _) (sq_nonneg _))]
  have hU1 : ∀ q, potentialEnergy (fun z ↦ uX (e z).2) (φ q) = potentialEnergy uX (v q.2) :=
    fun q ↦ potentialEnergy_tensorL2 e (hb.orthonormal.1 q.1) _
  have hU2 : ∀ q, potentialEnergy (fun z ↦ uY (e z).1) (φ q) = potentialEnergy uY (w q.1) :=
    fun q ↦ by
      rw [hφ]
      simp only
      rw [tensorL2_swap]
      exact potentialEnergy_tensorL2 e' (ha.orthonormal.1 q.2) _
  have hU : ∑' q : ι' × ι, ENNReal.ofReal (b q.1 * a q.2) *
      potentialEnergy (fun z ↦ uX (e z).2 + uY (e z).1) (φ q) =
        ∑' k, ENNReal.ofReal (p k) * potentialEnergy (fun z ↦ uX (e z).2 + uY (e z).1) (ψ k) := by
    have h1 := (ha.tsum_potential hX1.summable hX).trans (tsum_potential_marginalFamily e hp0 hX)
    have h2 := (hb.tsum_potential hY1.summable hY).trans (tsum_potential_marginalFamily e' hp0 hY)
    simp only [hadd, mul_add, tsum_add]
    refine congrArg₂ _ (Eq.trans ?_ h1) (Eq.trans ?_ h2)
    · simp only [hU1, ENNReal.ofReal_mul (hb0 _), mul_assoc, tsum_prod',
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_ofReal_eq_one hb0 hb1, one_mul]
    · rw [tsum_prod']
      refine tsum_congr fun i ↦ ?_
      simp only [hU2, ENNReal.ofReal_mul (hb0 _)]
      rw [tsum_congr fun j ↦ mul_right_comm _ _ _, ENNReal.tsum_mul_left,
        tsum_ofReal_eq_one ha0 ha1, mul_one]
  -- the means of the bounded operators
  have hTX := ha.hasSum_expectation hX1.summable SX
  have hTX' := hasSum_inner_marginalFamily e hp0 hψ1 h.hasSum SX
  have hTY := hb.hasSum_expectation hY1.summable SY
  have hTY' := hasSum_inner_marginalFamily e' hp0 hψ1 h.hasSum SY
  set tX := ∑' q, ⟪marginalFamily e ψ p q, SX (marginalFamily e ψ p q)⟫_ℂ
  set tY := ∑' q, ⟪marginalFamily e' ψ p q, SY (marginalFamily e' ψ p q)⟫_ℂ
  obtain ⟨c, hc, hc1⟩ := exists_hasSum_inner_le C hp0 h.hasSum hψ1
  obtain ⟨c', hc', hc1'⟩ := exists_hasSum_inner_le C
    (fun q : ι' × ι ↦ mul_nonneg (hb0 q.1) (ha0 q.2)) hq1 hφo.1
  have ht := hasSum_re_inner_add hTX' hTY' hc
  have htX := hasSum_inner_tensorL2 e hb1 hb.orthonormal.1 hTX
  have htY : HasSum (fun q : ι' × ι ↦
      ((b q.1 * a q.2 : ℝ) : ℂ) * ⟪φ q, ampliation e' SY (φ q)⟫_ℂ) tY := by
    have h1 := (Equiv.prodComm ι' ι).hasSum_iff.2
      (hasSum_inner_tensorL2 e' ha1 ha.orthonormal.1 hTY)
    refine h1.congr_fun fun q ↦ ?_
    rw [hφ]
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [tensorL2_swap e, mul_comm (b q.1)]
  have ht' := hasSum_re_inner_add htX htY hc'
  have hmain := h.tsum_negMulLog_le (fun z ↦ add_nonneg (hX _) (hY _)) hT hβ hφo
    (fun q ↦ by simpa [hφo.1 q] using hψ (φ q)) (fun q ↦ mul_nonneg (hb0 q.1) (ha0 q.2)) hq1 hU.le
    ht ht'
  rw [tsum_negMulLog_mul hb0 ha0 hb1 ha1] at hmain
  rw [marginalEntropy, marginalEntropy, ha.entanglementEntropy_eq hX1,
    hb.entanglementEntropy_eq hY1, add_comm]
  refine hmain.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have h1 := abs_le.1 hc1
  have h2 := abs_le.1 hc1'
  simp only [Complex.add_re]
  nlinarith

end AreaLaw

end LGT

end
