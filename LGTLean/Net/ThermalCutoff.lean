/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SquareRootDistance
import LGTLean.Net.ThermalFamily

/-!
# The Gibbs state of a Hamiltonian that is truncated to finitely many basis states

Let `ρ` be the Gibbs state of `H = u + T` on `ℓ²(Z)`, or on a closed subspace, with a function
`u ≥ 0` of any size and a bounded self-adjoint operator `T` (`LGT.IsThermalFamily`). Let `Q` be
the projection onto the functions on a finite set `F ⊆ Z`, and let `ρ_F` be the Gibbs state of the
matrix `Q H Q` on the functions of the subspace with support in `F`. Let `t ≥ tr (ρ (1 - Q))`. Then

`|tr (ρ O) - tr (ρ_F O)| ≤ 2 ‖O‖ (2 t + β ‖T‖ t^{1/2})^{1/2}`

for every bounded operator `O` (`LGT.IsThermalFamily.norm_expectation_sub_le_of_cutoff`). So the
Gibbs state is close to that of the truncated Hamiltonian in trace norm **as soon as it has little
weight outside `F`**; nothing else is needed, in particular no bound of the change of `u` by `T`.

*Proof.* Let `ψ_k`, `λ_k` be the eigenvectors and eigenvalues of `H`, `φ_i`, `μ_i` those of `Q H Q`,
and `w_{ki} = |⟨ψ_k, φ_i⟩|²`. Let `S = ∑_{k, i} e^{-β λ_k/2} w_{ki} e^{-β μ_i/2}`. By Jensen's
inequality for the distribution of `H` in `φ_i`, `S ≥ ∑_i e^{-β μ_i}`, and so the truncated
partition function is at most the full one. By Jensen's inequality for the distribution of `Q H Q`
in `Q ψ_k`, where `⟨Q ψ_k, (H - λ_k) Q ψ_k⟩ = -⟨Q ψ_k, T (1 - Q) ψ_k⟩`, the sum `S` is at least
`(1 - t - (β/2) ‖T‖ t^{1/2}) ∑_k e^{-β λ_k}`. This bounds the overlap of the square roots of the two
states from below, and `LGTLean/Net/SquareRootDistance.lean` applies.

This file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

variable {Z η ι : Type*} [Fintype ι]

/-- The inner product with a function of finite support. -/
theorem inner_eq_sum_of_support {F : Finset Z} (f : ℓ²(Z, ℂ)) {g : ℓ²(Z, ℂ)}
    (hg : ∀ x ∉ F, g x = 0) : ⟪f, g⟫_ℂ = ∑ x ∈ F, ⟪f x, g x⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) f g).unique
    (hasSum_sum_of_ne_finset_zero fun x hx ↦ by rw [hg x hx, inner_zero_right])

/-- **The overlap of the square roots of two Gibbs states**, from the distributions `w_{ki} = |⟨ψ_k,
φ_i⟩|²`. The hypotheses are: the mean of `λ` in the distribution `w_{· i}` is at most `μ_i`; and the
sum of `(μ_i - λ_k) w_{ki}` over `i` is at most `τ` times the square root of the missing weight `s_k
= 1 - ∑_i w_{ki}`. -/
theorem overlap_ge_of_distribution [Nonempty ι] {w : η → ι → ℝ} {p lam s : η → ℝ} {m : ι → ℝ}
    {z β L τ t : ℝ} (hw0 : ∀ k i, 0 ≤ w k i) (hφψ : ∀ i, HasSum (fun k ↦ w k i) 1)
    (hp0 : ∀ k, 0 < p k) (hp : HasSum p 1) (hz : 0 < z)
    (hpe : ∀ k, p k = Real.exp (-(β * lam k)) / z) (hL : ∀ k, -L ≤ lam k) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmean : ∀ i, Summable (fun k ↦ w k i * lam k) ∧ ∑' k, w k i * lam k ≤ m i)
    (hs : ∀ k, s k = 1 - ∑ i, w k i) (hs0 : ∀ k, 0 ≤ s k)
    (hcomm : ∀ k, ∑ i, (m i - lam k) * w k i ≤ τ * √(s k)) (ht0 : 0 < t)
    (ht' : ∑' k, p k * s k ≤ t) :
    1 - (t + β / 2 * τ * √t) ≤ ∑' k, √(p k) *
      ∑ i, √(Real.exp (-(β * m i)) / ∑ j, Real.exp (-(β * m j))) * w k i := by
  classical
  set e : η → ℝ := fun k ↦ Real.exp (-(β / 2 * lam k)) with he
  set f : ι → ℝ := fun i ↦ Real.exp (-(β / 2 * m i)) with hf
  have he0 : ∀ k, 0 < e k := fun _ ↦ Real.exp_pos _
  have hf0 : ∀ i, 0 < f i := fun _ ↦ Real.exp_pos _
  have hee : ∀ k, e k * e k = z * p k := fun k ↦ by
    rw [hpe, mul_div_cancel₀ _ hz.ne', he, ← Real.exp_add]
    congr 1
    ring
  have hff : ∀ i, f i * f i = Real.exp (-(β * m i)) := fun i ↦ by
    rw [hf, ← Real.exp_add]
    congr 1
    ring
  set z' : ℝ := ∑ i, Real.exp (-(β * m i)) with hz'
  have hz'0 : 0 < z' := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw1 : ∀ k, ∑ i, w k i ≤ 1 := fun k ↦ by linarith [hs k, hs0 k]
  -- Jensen's inequality for the eigenvectors `φ i`
  have hwS : ∀ i, Summable fun k ↦ w k i * e k := fun i ↦ by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k i) (he0 k).le) (fun k ↦ ?_)
      ((hφψ i).summable.mul_right (Real.exp (β / 2 * L)))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw0 k i)
    nlinarith [hL k]
  have hJ1 : ∀ i, f i ≤ ∑' k, w k i * e k := fun i ↦ by
    obtain ⟨h2, h3⟩ := hmean i
    have h5 : HasSum (fun k ↦ f i * ((1 + β / 2 * m i) * w k i - β / 2 * (w k i * lam k)))
        (f i * ((1 + β / 2 * m i) * 1 - β / 2 * ∑' k, w k i * lam k)) :=
      (((hφψ i).mul_left _).sub (h2.hasSum.mul_left _)).mul_left _
    have h6 := hasSum_le (fun k ↦ ?_) h5 (hwS i).hasSum
    · refine le_trans ?_ h6
      have h7 : f i * 1 ≤ f i * ((1 + β / 2 * m i) * 1 - β / 2 * ∑' k, w k i * lam k) := by
        refine mul_le_mul_of_nonneg_left ?_ (hf0 i).le
        have h8 := mul_le_mul_of_nonneg_left h3 (half_pos hβ).le
        linarith
      linarith
    · have h7 : f i * (1 - β / 2 * (lam k - m i)) ≤ e k := by
        have h8 := Real.add_one_le_exp (-(β / 2 * (lam k - m i)))
        have h9 : e k = f i * Real.exp (-(β / 2 * (lam k - m i))) := by
          simp only [he, hf]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h9]
        exact mul_le_mul_of_nonneg_left (by linarith) (hf0 i).le
      calc _ = w k i * (f i * (1 - β / 2 * (lam k - m i))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (hw0 k i)
  -- the double sum
  have hSsum : HasSum (fun k ↦ e k * ∑ i, f i * w k i) (∑ i, f i * ∑' k, w k i * e k) := by
    refine (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (hwS i).hasSum.mul_left (f i)).congr_fun
      fun k ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set S := ∑ i, f i * ∑' k, w k i * e k with hSdef
  have hS1 : z' ≤ S := Finset.sum_le_sum fun i _ ↦ by
    rw [← hff]
    exact mul_le_mul_of_nonneg_left (hJ1 i) (hf0 i).le
  have hS2 : S ≤ (z + z') / 2 := by
    have h1 : HasSum (fun k ↦ (z * p k + ∑ i, f i * f i * w k i) / 2) ((z + z') / 2) := by
      have h2 := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (hφψ i).mul_left (f i * f i)
      have h3 := ((hp.mul_left z).add h2).div_const 2
      simpa only [mul_one, hff] using h3
    refine hasSum_le (fun k ↦ ?_) hSsum h1
    have h2 : e k * ∑ i, f i * w k i ≤ (e k * e k * ∑ i, w k i + ∑ i, f i * f i * w k i) / 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [mul_nonneg (hw0 k i) (sq_nonneg (e k - f i))]
    have h3 : e k * e k * ∑ i, w k i ≤ z * p k := by
      rw [hee]
      exact mul_le_of_le_one_right (mul_nonneg hz.le (hp0 k).le) (hw1 k)
    linarith
  have hzz : z' ≤ z := by linarith
  -- Jensen's inequality for the truncated eigenvectors
  have hJ2 : ∀ k, z * p k * (1 - s k - β / 2 * τ * √(s k)) ≤ e k * ∑ i, f i * w k i := fun k ↦ by
    have h1 := hcomm k
    have h2 : e k * (1 - s k - β / 2 * τ * √(s k)) ≤ ∑ i, f i * w k i := by
      have h3 : e k * (∑ i, w k i - β / 2 * ∑ i, (m i - lam k) * w k i) ≤ ∑ i, f i * w k i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h8 := Real.add_one_le_exp (-(β / 2 * (m i - lam k)))
        have h9 : f i = e k * Real.exp (-(β / 2 * (m i - lam k))) := by
          simp only [he, hf]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h9]
        calc _ = e k * (1 - β / 2 * (m i - lam k)) * w k i := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (he0 k).le) (hw0 k i)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (he0 k).le) h3
      have h4 : 1 - s k = ∑ i, w k i := by rw [hs]; ring
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h1 (half_pos hβ).le
      linarith
    rw [← hee, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (he0 k).le
  have hsS : Summable fun k ↦ p k * s k :=
    hp.summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp0 k).le (hs0 k)) fun k ↦
      mul_le_of_le_one_right (hp0 k).le (by
        rw [hs]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hw0 k i])
  have hr0 := Real.sqrt_pos.2 ht0
  have hrr := Real.mul_self_sqrt ht0.le
  have hS3 : z * (1 - (t + β / 2 * τ * √t)) ≤ S := by
    set r := √t
    have h1 : HasSum (fun k ↦ z * (p k * 1 - p k * s k -
        β / 2 * τ * ((p k * s k * r⁻¹ + p k * r) / 2)))
        (z * (1 * 1 - ∑' k, p k * s k - β / 2 * τ * (((∑' k, p k * s k) * r⁻¹ + 1 * r) / 2))) :=
      (((hp.mul_right 1).sub hsS.hasSum).sub
        ((((hsS.hasSum.mul_right r⁻¹).add (hp.mul_right r)).div_const 2).mul_left
          _)).mul_left z
    refine le_trans ?_ (hasSum_le (fun k ↦ ?_) h1 hSsum)
    · refine mul_le_mul_of_nonneg_left ?_ hz.le
      have h2 : (∑' k, p k * s k) * r⁻¹ ≤ r := by
        rw [← div_eq_mul_inv, div_le_iff₀ hr0, hrr]
        exact ht'
      have h3 : β / 2 * τ * (((∑' k, p k * s k) * r⁻¹ + 1 * r) / 2) ≤ β / 2 * τ * r :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · refine le_trans ?_ (hJ2 k)
      rw [mul_assoc z (p k)]
      refine mul_le_mul_of_nonneg_left ?_ hz.le
      have h2 : √(s k) ≤ (s k * r⁻¹ + r) / 2 := by
        have h3 := Real.mul_self_sqrt (hs0 k)
        have h4 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
        have h5 : 0 ≤ r⁻¹ * (√(s k) - r) ^ 2 := by positivity
        nlinarith
      have h3 : p k * (β / 2 * τ * √(s k)) ≤ p k * (β / 2 * τ * ((s k * r⁻¹ + r) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
          (hp0 k).le
      linarith
  -- the overlap of the square roots
  have hsqrtp : ∀ k, √(p k) = e k / √z := fun k ↦ by
    rw [eq_div_iff (Real.sqrt_pos.2 hz).ne', ← Real.sqrt_mul (hp0 k).le, mul_comm,
      ← hee, Real.sqrt_mul_self (he0 k).le]
  have hsqrtq : ∀ i, √(Real.exp (-(β * m i)) / z') = f i / √z' := fun i ↦ by
    rw [Real.sqrt_div (Real.exp_pos _).le, ← hff, Real.sqrt_mul_self (hf0 i).le]
  have hoverlap : ∑' k, √(p k) * ∑ i, √(Real.exp (-(β * m i)) / z') * w k i = S / (√z * √z') := by
    rw [← (hSsum.div_const (√z * √z')).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [hsqrtp, hsqrtq]
    rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  refine le_trans ?_ hoverlap.ge
  have h1 : 0 < √z * √z' := mul_pos (Real.sqrt_pos.2 hz) (Real.sqrt_pos.2 hz'0)
  have h2 : √z * √z' ≤ z := by
    calc √z * √z' ≤ √z * √z := by gcongr
      _ = z := Real.mul_self_sqrt hz.le
  have h3 : 0 ≤ S := hz'0.le.trans hS1
  rw [le_div_iff₀ h1]
  by_cases h4 : 0 ≤ 1 - (t + β / 2 * τ * √t)
  · calc _ ≤ (1 - (t + β / 2 * τ * √t)) * z := mul_le_mul_of_nonneg_left h2 h4
      _ ≤ S := by rw [mul_comm]; exact hS3
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h4).le h1.le).trans h3


namespace IsThermalFamily

variable {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ}
  {z : ℝ} (h : IsThermalFamily u T β ψ lam p z)

include h

/-- **The commutator of the cutoff with the Hamiltonian** between an eigenvector `ψ_k` of `u + T`
and an eigenvector `φ` of the truncated Hamiltonian; `χ` is the truncated `ψ_k`. -/
theorem sub_mul_inner_of_cutoff (hT : IsSelfAdjoint T) {F : Finset Z} {φ χ : ℓ²(Z, ℂ)} {m : ℝ}
    (hφF : ∀ x ∉ F, φ x = 0) (hφ : ∀ x ∈ F, u x * φ x + T φ x = m * φ x) {k : η}
    (hχF : ∀ x ∉ F, χ x = 0) (hχ : ∀ x ∈ F, χ x = ψ k x) :
    ((m : ℂ) - lam k) * ⟪ψ k, φ⟫_ℂ = ⟪T (χ - ψ k), φ⟫_ℂ := by
  have h1 : (m : ℂ) * ⟪ψ k, φ⟫_ℂ = ∑ x ∈ F, (u x : ℂ) * ⟪ψ k x, φ x⟫_ℂ + ⟪T χ, φ⟫_ℂ := by
    have h2 : ⟪T χ, φ⟫_ℂ = ⟪χ, T φ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
    have h3 : ⟪χ, T φ⟫_ℂ = ∑ x ∈ F, ⟪χ x, T φ x⟫_ℂ :=
      (lp.hasSum_inner (𝕜 := ℂ) χ (T φ)).unique
        (hasSum_sum_of_ne_finset_zero fun x hx ↦ by rw [hχF x hx, inner_zero_left])
    rw [h2, h3, inner_eq_sum_of_support _ hφF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hχ x hx, RCLike.inner_apply, RCLike.inner_apply]
    linear_combination -(starRingEnd ℂ) (ψ k x) * hφ x hx
  have h4 : (lam k : ℂ) * ⟪ψ k, φ⟫_ℂ =
      ∑ x ∈ F, (u x : ℂ) * ⟪ψ k x, φ x⟫_ℂ + ⟪T (ψ k), φ⟫_ℂ := by
    rw [inner_eq_sum_of_support _ hφF, inner_eq_sum_of_support _ hφF, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h5 := congrArg (starRingEnd ℂ) (h.eigen k x)
    simp only [map_add, map_mul, Complex.conj_ofReal] at h5
    rw [RCLike.inner_apply, RCLike.inner_apply]
    linear_combination -(φ x) * h5
  rw [sub_mul, h1, h4, map_sub, inner_sub_left]
  ring

variable (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T)

include hu hT

/-- **The Gibbs state is close to that of the truncated Hamiltonian** if it has little weight
outside the finite set `F`. The vectors `φ_i` are an orthonormal basis of the functions of the
subspace with support in `F`, and eigenvectors of the truncated Hamiltonian with the eigenvalues
`μ_i`. -/
theorem norm_expectation_sub_le_of_cutoff (hβ : 0 < β) {F : Finset Z} [Nonempty ι]
    {φ : ι → ℓ²(Z, ℂ)} {m : ι → ℝ} (hφ : Orthonormal ℂ φ) (hφF : ∀ i, ∀ x ∉ F, φ i x = 0)
    (hφe : ∀ i, ∀ x ∈ F, u x * φ i x + T (φ i) x = m i * φ i x)
    (hφψ : ∀ i, HasSum (fun k ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2) 1)
    (hcomp : ∀ k, ∀ x ∈ F, ψ k x = ∑ i, ⟪φ i, ψ k⟫_ℂ * φ i x) {t : ℝ} (ht0 : 0 < t)
    (ht : ∑' k, p k * (1 - ∑ x ∈ F, ‖ψ k x‖ ^ 2) ≤ t) (O : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) {x : ℂ}
    (hx : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x) :
    ‖x - ∑ i, ((Real.exp (-(β * m i)) / ∑ j, Real.exp (-(β * m j)) : ℝ) : ℂ) *
      ⟪φ i, O (φ i)⟫_ℂ‖ ≤ 2 * ‖O‖ * √(2 * t + β * ‖T‖ * √t) := by
  classical
  set w : η → ι → ℝ := fun k i ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2 with hw
  have hw0 : ∀ k i, 0 ≤ w k i := fun _ _ ↦ sq_nonneg _
  -- the truncated eigenvectors
  set χ : η → ℓ²(Z, ℂ) := fun k ↦ ∑ i, ⟪φ i, ψ k⟫_ℂ • φ i with hχ
  have hχx : ∀ k x, χ k x = ∑ i, ⟪φ i, ψ k⟫_ℂ * φ i x := fun k x ↦ by
    rw [hχ]
    simp only
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  have hχF : ∀ k, ∀ x ∉ F, χ k x = 0 := fun k x hx ↦ by
    rw [hχx]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hφF i x hx, mul_zero]
  have hχψ : ∀ k, ∀ x ∈ F, χ k x = ψ k x := fun k x hx ↦ by rw [hχx, ← hcomp k x hx]
  have hwsum : ∀ k, ⟪ψ k, χ k⟫_ℂ = ((∑ i, w k i : ℝ) : ℂ) := fun k ↦ by
    rw [hχ]
    simp only
    rw [inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (φ i) (ψ k), Complex.conj_mul', hw]
    push_cast
    rfl
  have hF : ∀ k, ∑ x ∈ F, ‖ψ k x‖ ^ 2 = ∑ i, w k i := fun k ↦ by
    have h1 := hwsum k
    rw [inner_eq_sum_of_support _ (hχF k)] at h1
    apply Complex.ofReal_injective
    rw [← h1]
    push_cast
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hχψ k x hx, inner_self_eq_norm_sq_to_K]
    rfl
  have hχn : ∀ k, ‖χ k‖ ^ 2 = ∑ i, w k i := fun k ↦ by
    have h1 : ⟪χ k, χ k⟫_ℂ = ⟪ψ k, χ k⟫_ℂ := by
      rw [inner_eq_sum_of_support _ (hχF k), inner_eq_sum_of_support _ (hχF k)]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hχψ k x hx]
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (χ k)
    rw [h1, hwsum] at h2
    exact Complex.ofReal_injective (by simpa using h2.symm)
  set s : η → ℝ := fun k ↦ 1 - ∑ i, w k i with hs
  have hsn : ∀ k, ‖χ k - ψ k‖ ^ 2 = s k := fun k ↦ by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hwsum, hχn, h.orthonormal.1]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, hs]
    ring
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ hsn k ▸ sq_nonneg _
  have hw1 : ∀ k, ∑ i, w k i ≤ 1 := fun k ↦ by
    have := hs0 k
    simp only [hs] at this
    linarith
  have hmean : ∀ i, Summable (fun k ↦ w k i * lam k) ∧ ∑' k, w k i * lam k ≤ m i := fun i ↦ by
    have h1 : HasSum (fun x ↦ u x * ‖φ i x‖ ^ 2) (∑ x ∈ F, u x * ‖φ i x‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun x hx ↦ by rw [hφF i x hx]; simp
    obtain ⟨h2, h3⟩ := h.summable_and_tsum_le hu hT (hφψ i) (hφ.1 i) h1
    have h4 : (∑ x ∈ F, u x * ‖φ i x‖ ^ 2) + (⟪φ i, T (φ i)⟫_ℂ).re = m i := by
      have h5 : ((∑ x ∈ F, u x * ‖φ i x‖ ^ 2 : ℝ) : ℂ) + ⟪φ i, T (φ i)⟫_ℂ = m i := by
        have h6 : ⟪φ i, T (φ i)⟫_ℂ = ∑ x ∈ F, ⟪φ i x, T (φ i) x⟫_ℂ :=
          (lp.hasSum_inner (𝕜 := ℂ) (φ i) (T (φ i))).unique
            (hasSum_sum_of_ne_finset_zero fun x hx ↦ by rw [hφF i x hx, inner_zero_left])
        have h7 : ((1 : ℝ) : ℂ) = ∑ x ∈ F, ⟪φ i x, φ i x⟫_ℂ := by
          rw [← inner_eq_sum_of_support _ (hφF i), inner_self_eq_norm_sq_to_K, hφ.1]
          simp
        calc _ = ∑ x ∈ F, (m i : ℂ) * ⟪φ i x, φ i x⟫_ℂ := by
              rw [h6]
              push_cast
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [RCLike.inner_apply, RCLike.inner_apply, ← Complex.mul_conj']
              linear_combination (starRingEnd ℂ) (φ i x) * hφe i x hx
          _ = _ := by rw [← Finset.mul_sum, ← h7]; simp
      have h6 := congrArg Complex.re h5
      rwa [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h6
    exact ⟨h2, h4 ▸ h3⟩
  have hcomm : ∀ k, ∑ i, (m i - lam k) * w k i ≤ ‖T‖ * √(s k) := fun k ↦ by
    have h2 : ((∑ i, (m i - lam k) * w k i : ℝ) : ℂ) = ⟪T (χ k - ψ k), χ k⟫_ℂ := by
      conv_rhs => rw [hχ]
      simp only
      rw [inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, ← h.sub_mul_inner_of_cutoff hT (hφF i) (hφe i) (hχF k) (hχψ k),
        ← inner_conj_symm (φ i) (ψ k), hw]
      push_cast
      rw [← Complex.conj_mul']
      ring
    have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (T (χ k - ψ k)) (χ k))
    rw [← h2, Complex.ofReal_re] at h3
    have h4 : ‖χ k‖ ≤ 1 := by
      have := hχn k ▸ hw1 k
      nlinarith [norm_nonneg (χ k)]
    have h5 : ‖χ k - ψ k‖ = √(s k) := by rw [← hsn, Real.sqrt_sq (norm_nonneg _)]
    calc _ ≤ _ := h3
      _ ≤ ‖T‖ * ‖χ k - ψ k‖ * 1 := mul_le_mul (T.le_opNorm _) h4 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one, h5]
  have hδ : 0 < t + β / 2 * ‖T‖ * √t := by positivity
  have hoverlap := overlap_ge_of_distribution hw0 hφψ h.weight_pos h.hasSum h.pos h.weight_eq
    (h.neg_le_eigenvalue hu) hβ (norm_nonneg T) hmean (fun _ ↦ rfl) hs0 hcomm ht0
    (by simpa only [hF] using ht)
  have hz'0 : 0 < ∑ i, Real.exp (-(β * m i)) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have key := norm_expectation_sub_le_of_overlap h.orthonormal (fun k ↦ (h.weight_pos k).le)
    h.hasSum hφ hφψ (q := fun i ↦ Real.exp (-(β * m i)) / ∑ j, Real.exp (-(β * m j)))
    (fun i ↦ div_nonneg (Real.exp_pos _).le hz'0.le)
    (by rw [← Finset.sum_div, div_self hz'0.ne']) hδ hoverlap O hx
  rwa [show 2 * (t + β / 2 * ‖T‖ * √t) = 2 * t + β * ‖T‖ * √t by ring] at key

end IsThermalFamily

end LGT

end
