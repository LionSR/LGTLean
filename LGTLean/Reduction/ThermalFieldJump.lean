/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SubspaceGroundEnergy
import LGTLean.Reduction.ThermalExchange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Long-range order at zero field implies a jump of the order parameter

Let `H = u + ∑_i T_i` with a function `u ≥ 0` of the configurations and bounded operators `T_i`, let
`g` be a function of the configurations with `|g| ≤ G`, and let `C` be a unitary symmetry of `H`
that changes the sign of `g`. Let every `T_i` change `g` by exactly `± δ_i`. Let `⟨·⟩_s` be the
Gibbs state of `H - s g` at the inverse temperature `β`, on a closed subspace. Then for all `s > 0`
(`LGT.IsThermalFamily.le_configMean_of_field`)

`⟨g⟩_s ≥ ⟨g²⟩_0 / G - κ / s - log 2 / (β s)`, `κ = ∑_i ‖T_i‖ (1 - cos (π δ_i / (4 G)))`.

If `g` is the sum of the order parameters of `V` sites, `G = V`, `⟨g²⟩_0 ≥ (1 - ε) V²` and
`∑_i ‖T_i‖ = O(V)`, then `κ = O(1/V)`, and the mean of `g / V` is at least `1 - ε - O(1/V)` for
every fixed `s > 0`: long-range order at zero field implies a first-order transition.

*Proof.* Let `c₊ = cos (π (G - g) / (4 G))` and `c₋ = sin (π (G - g) / (4 G))`. For an eigenvector
`ψ` of `H` with the eigenvalue `λ` consider the two vectors `c₊ ψ` and `C c₋ ψ`. The sum of their
mean energies in `H - s g` is at most `λ + κ - s ⟨g²⟩/G`, because
`c₊ T_i c₊ + c₋ T_i c₋ = cos (π δ_i / (4 G)) T_i` and `c₊² - c₋² = sin (π g / (2 G))`. The
inequality of Peierls for the two families of vectors, and Jensen's inequality for the weights at
zero field, give `Z(0) e^{β (s ⟨g²⟩_0/G - κ)} ≤ 2 Z(s)`. In the same way
`Z(s) e^{-β s ⟨g⟩_s} ≤ Z(0)`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace IsThermalFamily

variable {Z η η' : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {z : ℝ}

/-- A constant in the energy. -/
theorem add_const (h : IsThermalFamily u T β ψ lam p z) (c : ℝ) :
    IsThermalFamily (fun x ↦ u x + c) T β ψ (fun k ↦ lam k + c) p (z * Real.exp (-(β * c))) where
  orthonormal := h.orthonormal
  eigen k x := by
    push_cast
    linear_combination h.eigen k x
  pos := mul_pos h.pos (Real.exp_pos _)
  weight_eq k := by
    rw [h.weight_eq, show -(β * (lam k + c)) = -(β * lam k) + -(β * c) by ring, Real.exp_add,
      mul_div_mul_right _ _ (Real.exp_pos _).ne']
  hasSum := h.hasSum

/-- **The inequality of Peierls for one family of trial vectors.** Let `a_j`, `j ∈ J`, be vectors in
the closed span of the eigenvectors, `∑_j ‖a_j‖² = 1`, with the sum `E` of their mean energies. Then
`e^{-β E}` is at most the mean of `e^{-β λ_k}` with the weights `∑_j |⟨ψ_k, a_j⟩|²`. -/
theorem exp_neg_energy_le (h : IsThermalFamily u T β ψ lam p z) (hu : ∀ x, 0 ≤ u x)
    (hT : IsSelfAdjoint T) (hβ : 0 ≤ β) {J : Type*} [Fintype J] {a : J → ℓ²(Z, ℂ)}
    (ha : ∀ j, HasSum (fun k ↦ ‖⟪ψ k, a j⟫_ℂ‖ ^ 2) (‖a j‖ ^ 2)) (ha1 : ∑ j, ‖a j‖ ^ 2 = 1)
    {e : J → ℝ} (he : ∀ j, HasSum (fun x ↦ u x * ‖a j x‖ ^ 2) (e j)) {E : ℝ}
    (hE : ∑ j, (e j + (⟪a j, T (a j)⟫_ℂ).re) ≤ E) :
    Real.exp (-(β * E)) ≤ ∑' k, (∑ j, ‖⟪ψ k, a j⟫_ℂ‖ ^ 2) * (z * p k) ∧
      Summable fun k ↦ (∑ j, ‖⟪ψ k, a j⟫_ℂ‖ ^ 2) * (z * p k) := by
  set w : η → ℝ := fun k ↦ ∑ j, ‖⟪ψ k, a j⟫_ℂ‖ ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw1 : HasSum w 1 := ha1 ▸ hasSum_sum fun j _ ↦ ha j
  have hwle : ∀ k, w k ≤ 1 := fun k ↦ by
    simpa using sum_le_hasSum {k} (fun i _ ↦ hw0 i) hw1
  -- the mean energy
  have h1 : ∀ F : Finset η, ∑ k ∈ F, (lam k + ‖T‖) * w k ≤ E + ‖T‖ := fun F ↦ by
    calc _ = ∑ j, ∑ k ∈ F, (lam k + ‖T‖) * ‖⟪ψ k, a j⟫_ℂ‖ ^ 2 := by
          simp only [hw, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ j, (e j + (⟪a j, T (a j)⟫_ℂ).re + ‖T‖ * ‖a j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ h.sum_mul_sq_norm_inner_le hu hT (he j) F
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, mul_one]
          linarith
  have h2 : ∀ k, 0 ≤ (lam k + ‖T‖) * w k := fun k ↦
    mul_nonneg (by linarith [h.neg_le_eigenvalue hu k]) (hw0 k)
  have h3 := summable_of_sum_le h2 h1
  have h4 : HasSum (fun k ↦ lam k * w k) ((∑' k, (lam k + ‖T‖) * w k) - ‖T‖ * 1) :=
    (h3.hasSum.sub (hw1.mul_left ‖T‖)).congr_fun fun k ↦ by ring
  set m := (∑' k, (lam k + ‖T‖) * w k) - ‖T‖ * 1 with hm
  have hmE : m ≤ E := by linarith [h3.tsum_le_of_sum_le h1]
  have hzp : ∀ k, z * p k = Real.exp (-(β * lam k)) := fun k ↦ by
    rw [h.weight_eq, mul_div_cancel₀ _ h.pos.ne']
  have hs : Summable fun k ↦ w k * (z * p k) :=
    (h.hasSum.summable.mul_left z).of_nonneg_of_le
      (fun k ↦ mul_nonneg (hw0 k) (mul_nonneg h.pos.le (h.weight_pos k).le))
      fun k ↦ mul_le_of_le_one_left (mul_nonneg h.pos.le (h.weight_pos k).le) (hwle k)
  refine ⟨?_, hs⟩
  -- the tangent line
  have h5 : HasSum (fun k ↦ w k * (Real.exp (-(β * m)) * (1 - β * (lam k - m))))
      (Real.exp (-(β * m)) * ((1 + β * m) * 1 - β * m)) :=
    (((hw1.mul_left (1 + β * m)).sub (h4.mul_left β)).mul_left _).congr_fun fun k ↦ by ring
  calc _ ≤ Real.exp (-(β * m)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hmE hβ))
    _ = Real.exp (-(β * m)) * ((1 + β * m) * 1 - β * m) := by ring
    _ ≤ _ := by
        refine hasSum_le (fun k ↦ ?_) h5 hs.hasSum
        refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
        rw [hzp, show -(β * lam k) = -(β * m) + -(β * (lam k - m)) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(β * (lam k - m)))])
          (Real.exp_pos _).le

/-- **The inequality of Peierls for the images of an orthonormal family.** Let `A_j`, `j ∈ J`, be
contractions, `φ_i` orthonormal vectors, and `E_i` the sum over `j` of the mean energies of
`A_j φ_i`, `∑_j ‖A_j φ_i‖² = 1`. Then `∑_i e^{-β E_i} ≤ |J| Z`. -/
theorem sum_exp_neg_energy_le_card (h : IsThermalFamily u T β ψ lam p z) (hu : ∀ x, 0 ≤ u x)
    (hT : IsSelfAdjoint T) (hβ : 0 ≤ β) {J : Type*} [Fintype J]
    {A : J → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hA : ∀ j, ‖A j‖ ≤ 1) {φ : η' → ℓ²(Z, ℂ)}
    (hφ : Orthonormal ℂ φ)
    (ha : ∀ i j, HasSum (fun k ↦ ‖⟪ψ k, A j (φ i)⟫_ℂ‖ ^ 2) (‖A j (φ i)‖ ^ 2))
    (ha1 : ∀ i, ∑ j, ‖A j (φ i)‖ ^ 2 = 1) {e : η' → J → ℝ}
    (he : ∀ i j, HasSum (fun x ↦ u x * ‖A j (φ i) x‖ ^ 2) (e i j)) {E : η' → ℝ}
    (hE : ∀ i, ∑ j, (e i j + (⟪A j (φ i), T (A j (φ i))⟫_ℂ).re) ≤ E i) (F : Finset η') :
    ∑ i ∈ F, Real.exp (-(β * E i)) ≤ Fintype.card J * z := by
  have h1 := fun i ↦ h.exp_neg_energy_le hu hT hβ (ha i) (ha1 i) (he i) (hE i)
  refine (Finset.sum_le_sum fun i _ ↦ (h1 i).1).trans ?_
  rw [← Summable.tsum_finsetSum fun i _ ↦ (h1 i).2]
  have h2 : HasSum (fun k ↦ (Fintype.card J : ℝ) * (z * p k)) (Fintype.card J * (z * 1)) :=
    (h.hasSum.mul_left z).mul_left _
  rw [mul_one] at h2
  refine hasSum_le (fun k ↦ ?_) (summable_sum fun i _ ↦ (h1 i).2).hasSum h2
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg h.pos.le (h.weight_pos k).le)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans_eq (by simp)
  have h3 := hφ.sum_inner_products_le (x := ContinuousLinearMap.adjoint (A j) (ψ k)) (s := F)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) (h3.trans ?_)
  · rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  · refine pow_le_one₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [h.orthonormal.1, mul_one, LinearIsometryEquiv.norm_map]
    exact hA j

/-- Jensen's inequality for the weights of the Gibbs state. -/
theorem mul_exp_neg_le (h : IsThermalFamily u T β ψ lam p z) {E : η → ℝ} {D R : ℝ}
    (hD : HasSum (fun k ↦ p k * (E k - lam k)) D)
    (hR : ∀ F : Finset η, ∑ k ∈ F, Real.exp (-(β * E k)) ≤ R) : z * Real.exp (-(β * D)) ≤ R := by
  have h1 : HasSum (fun k ↦ z * Real.exp (-(β * D)) * (p k * (1 - β * (E k - lam k - D))))
      (z * Real.exp (-(β * D)) * ((1 + β * D) * 1 - β * D)) :=
    (((h.hasSum.mul_left (1 + β * D)).sub (hD.mul_left β)).mul_left _).congr_fun fun k ↦ by ring
  have h2 : z * Real.exp (-(β * D)) * ((1 + β * D) * 1 - β * D) = z * Real.exp (-(β * D)) := by
    ring
  rw [h2] at h1
  refine hasSum_le_of_sum_le h1 fun F ↦ le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hR F)
  have hzp : z * p k = Real.exp (-(β * lam k)) := by
    rw [h.weight_eq, mul_div_cancel₀ _ h.pos.ne']
  calc _ = z * p k * (Real.exp (-(β * D)) * (1 - β * (E k - lam k - D))) := by ring
    _ ≤ z * p k * (Real.exp (-(β * D)) * Real.exp (-(β * (E k - lam k - D)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
          (mul_nonneg h.pos.le (h.weight_pos k).le)
        linarith [Real.add_one_le_exp (-(β * (E k - lam k - D)))]
    _ = _ := by
        rw [hzp, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end IsThermalFamily

/-! ### Multiplication with functions of the order parameter -/

section Exchange

variable {Z : Type*} {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

/-- An unbounded potential in the image of a vector under a symmetry. -/
theorem hasSum_potential_map (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) {v v' : Z → ℝ}
    (hv : ∀ x y, C (ketL2 y) x ≠ 0 → v' x = v y) {φ χ : ℓ²(Z, ℂ)}
    (hχ : ∀ x, χ x = v x * φ x) {e : ℝ} (he : HasSum (fun x ↦ v x * ‖φ x‖ ^ 2) e) :
    HasSum (fun x ↦ v' x * ‖C φ x‖ ^ 2) e := by
  have h1 : ∀ x, C χ x = v' x * C φ x := fun x ↦ by
    refine (hasSum_apply_ketL2 C χ x).unique (((hasSum_apply_ketL2 C φ x).mul_left
      (v' x : ℂ)).congr_fun
      fun y ↦ ?_)
    rw [hχ]
    by_cases h4 : C (ketL2 y) x = 0
    · rw [h4, mul_zero, mul_zero, mul_zero]
    · rw [hv x y h4]
      ring
  have key : ∀ (w : Z → ℝ) (φ χ : ℓ²(Z, ℂ)), (∀ x, χ x = w x * φ x) →
      HasSum (fun x ↦ w x * ‖φ x‖ ^ 2) (⟪φ, χ⟫_ℂ).re := fun w φ χ h ↦ by
    refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) φ χ)).congr_fun fun x ↦ ?_
    rw [RCLike.inner_apply, h, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 := key v' (C φ) (C χ) h1
  rwa [hC, (key v φ χ hχ).unique he] at h2

theorem norm_mulOp_le_one {f : Z → ℝ} (hf : ∀ x, |f x| ≤ 1) : ‖mulOp f 1 hf‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ norm_mulOp_apply_le _ _ _ zero_le_one φ

theorem inner_mulOp_comm {f : Z → ℝ} (hf : ∀ x, |f x| ≤ 1) (φ χ : ℓ²(Z, ℂ)) :
    ⟪mulOp f 1 hf φ, χ⟫_ℂ = ⟪φ, mulOp f 1 hf χ⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
    ((lp.hasSum_inner (𝕜 := ℂ) φ (mulOp f 1 hf χ)).congr_fun fun x ↦ ?_)
  rw [RCLike.inner_apply, RCLike.inner_apply, mulOp_apply, mulOp_apply, map_mul,
    Complex.conj_ofReal]
  ring

/-- **Localization without an error of commutators.** If a bounded operator changes `θ` by exactly
`± δ`, then `cos θ · A · cos θ + sin θ · A · sin θ = cos δ · A`. -/
theorem mulOp_cos_add_mulOp_sin {A : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {θ : Z → ℝ} {δ : ℝ}
    (hA : ∀ x y, A (ketL2 y) x ≠ 0 → |θ x - θ y| = δ) (φ : ℓ²(Z, ℂ)) :
    mulOp (fun x ↦ Real.cos (θ x)) 1 (fun _ ↦ Real.abs_cos_le_one _)
        (A (mulOp (fun x ↦ Real.cos (θ x)) 1 (fun _ ↦ Real.abs_cos_le_one _) φ)) +
      mulOp (fun x ↦ Real.sin (θ x)) 1 (fun _ ↦ Real.abs_sin_le_one _)
        (A (mulOp (fun x ↦ Real.sin (θ x)) 1 (fun _ ↦ Real.abs_sin_le_one _) φ)) =
      (Real.cos δ : ℂ) • A φ := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [lp.coeFn_add, Pi.add_apply, mulOp_apply, mulOp_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  refine (((hasSum_apply_ketL2 A _ x).mul_left _).add ((hasSum_apply_ketL2 A _ x).mul_left
    _)).unique
    (((hasSum_apply_ketL2 A φ x).mul_left (Real.cos δ : ℂ)).congr_fun fun y ↦ ?_)
  rw [mulOp_apply, mulOp_apply]
  by_cases h : A (ketL2 y) x = 0
  · simp [h]
  · have h1 : Real.cos δ = Real.cos (θ x) * Real.cos (θ y) + Real.sin (θ x) * Real.sin (θ y) := by
      rw [← hA x y h, Real.cos_abs, Real.cos_sub]
    rw [h1]
    push_cast
    ring

end Exchange

/-! ### The jump -/

theorem sq_div_le_mul_sin {g G : ℝ} (hG : 0 < G) (hg : |g| ≤ G) :
    g ^ 2 / G ≤ g * Real.sin (Real.pi * g / (2 * G)) := by
  have key : ∀ g, 0 ≤ g → g ≤ G → g ^ 2 / G ≤ g * Real.sin (Real.pi * g / (2 * G)) := by
    intro g h0 h1
    have h2 := Real.mul_le_sin (x := Real.pi * g / (2 * G)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos])
    have h3 : 2 / Real.pi * (Real.pi * g / (2 * G)) = g / G := by
      field_simp
    rw [h3] at h2
    calc g ^ 2 / G = g * (g / G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
  rcases le_total 0 g with h | h
  · exact key g h ((le_abs_self g).trans hg)
  · have h1 := key (-g) (by linarith) ((neg_le_abs g).trans hg)
    have h2 : Real.pi * -g / (2 * G) = -(Real.pi * g / (2 * G)) := by ring
    rw [h2, Real.sin_neg, neg_sq] at h1
    linarith

namespace IsThermalFamily

variable {Z η η' I : Type*} [Fintype I] {u g : Z → ℝ} {T : I → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {β s G : ℝ} {ψ : η → ℓ²(Z, ℂ)} {φ : η' → ℓ²(Z, ℂ)} {lam p : η → ℝ} {mu q : η' → ℝ} {z w : ℝ}
  {C : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {δ : I → ℝ}

/-- **The energy of the two trial vectors** `cos θ ψ` and `C sin θ ψ`, `θ = π (G - g) / (4 G)`. -/
theorem trial_energy_le (h : IsThermalFamily u (∑ i, T i) β ψ lam p z) (hs : 0 ≤ s)
    (hG : 0 < G) (hg : ∀ x, |g x| ≤ G)
    (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) (hCT : Commute C (∑ i, T i))
    (hCu : ∀ x y, C (ketL2 y) x ≠ 0 → u x = u y) (hCg : ∀ x y, C (ketL2 y) x ≠ 0 → g x = -g y)
    (hδ : ∀ i x y, T i (ketL2 y) x ≠ 0 → |g x - g y| = δ i) (k : η) :
    ∃ e₁ e₂ : ℝ,
      HasSum (fun x ↦ (u x - s * g x + s * G) * ‖mulOp
        (fun x ↦ Real.cos (Real.pi * (G - g x) / (4 * G))) 1 (fun _ ↦ Real.abs_cos_le_one _)
          (ψ k) x‖ ^ 2) e₁ ∧
      HasSum (fun x ↦ (u x - s * g x + s * G) * ‖C (mulOp
        (fun x ↦ Real.sin (Real.pi * (G - g x) / (4 * G))) 1 (fun _ ↦ Real.abs_sin_le_one _)
          (ψ k)) x‖ ^ 2) e₂ ∧
      e₁ + (⟪mulOp (fun x ↦ Real.cos (Real.pi * (G - g x) / (4 * G))) 1
          (fun _ ↦ Real.abs_cos_le_one _) (ψ k), (∑ i, T i) (mulOp
            (fun x ↦ Real.cos (Real.pi * (G - g x) / (4 * G))) 1 (fun _ ↦ Real.abs_cos_le_one _)
              (ψ k))⟫_ℂ).re +
        (e₂ + (⟪C (mulOp (fun x ↦ Real.sin (Real.pi * (G - g x) / (4 * G))) 1
          (fun _ ↦ Real.abs_sin_le_one _) (ψ k)), (∑ i, T i) (C (mulOp
            (fun x ↦ Real.sin (Real.pi * (G - g x) / (4 * G))) 1 (fun _ ↦ Real.abs_sin_le_one _)
              (ψ k)))⟫_ℂ).re) ≤
        lam k + (∑ i, ‖T i‖ * (1 - Real.cos (Real.pi * δ i / (4 * G))) + s * G -
          s * ∑' x, g x ^ 2 / G * ‖ψ k x‖ ^ 2) := by
  set θ : Z → ℝ := fun x ↦ Real.pi * (G - g x) / (4 * G) with hθ
  set P := mulOp (fun x ↦ Real.cos (θ x)) 1 (fun _ ↦ Real.abs_cos_le_one _) with hP
  set M := mulOp (fun x ↦ Real.sin (θ x)) 1 (fun _ ↦ Real.abs_sin_le_one _) with hM
  have hψ1 := h.orthonormal.1 k
  have hU := h.hasSum_potential k
  have hN := FluxTail.hasSum_norm_sq (ψ k)
  rw [hψ1, one_pow] at hN
  have hnP : ∀ x, ‖P (ψ k) x‖ ^ 2 = Real.cos (θ x) ^ 2 * ‖ψ k x‖ ^ 2 := fun x ↦ by
    rw [hP, mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnM : ∀ x, ‖M (ψ k) x‖ ^ 2 = Real.sin (θ x) ^ 2 * ‖ψ k x‖ ^ 2 := fun x ↦ by
    rw [hM, mulOp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- summability
  have hsum : ∀ f f' : Z → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |f' x| ≤ 2 * (s * G)) →
      Summable fun x ↦ (u x * f x + f' x) * ‖ψ k x‖ ^ 2 := fun f f' hf hf' ↦ by
    have h1 : Summable fun x ↦ f x * (u x * ‖ψ k x‖ ^ 2) :=
      Summable.of_norm_bounded hU.summable.norm fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs (f x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
    exact (h1.add (summable_mul_of_bounded hf' (ψ k))).congr fun x ↦ by ring
  have hsG : ∀ (σ : ℝ) x, |σ| = 1 → |σ * (s * g x) + s * G| ≤ 2 * (s * G) := fun σ x hσ ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (mul_nonneg hs hG.le)]
    nlinarith [mul_le_mul_of_nonneg_left (hg x) hs]
  have hcos1 : ∀ x, |Real.cos (θ x) ^ 2| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.cos_sq_le_one _
  have hsin1 : ∀ x, |Real.sin (θ x) ^ 2| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  have hmul : ∀ (c d : ℝ), |c| ≤ 1 → |d| ≤ 2 * (s * G) → |d * c| ≤ 2 * (s * G) :=
    fun c d hc hd ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hd
  have hS₁ : Summable fun x ↦ (u x - s * g x + s * G) * ‖P (ψ k) x‖ ^ 2 :=
    (hsum _ _ hcos1 fun x ↦ hmul _ _ (hcos1 x) (hsG (-1) x (by simp))).congr fun x ↦ by
      rw [hnP]
      ring
  have hS₂ : Summable fun x ↦ (u x + s * g x + s * G) * ‖M (ψ k) x‖ ^ 2 :=
    (hsum _ _ hsin1 fun x ↦ hmul _ _ (hsin1 x) (hsG 1 x (by simp))).congr fun x ↦ by
      rw [hnM]
      ring
  -- the potential in the second vector
  obtain ⟨S, hS⟩ : ∃ S : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ), S = ∑ i, T i := ⟨_, rfl⟩
  have h2 : HasSum (fun x ↦ (u x - s * g x + s * G) * ‖C (M (ψ k)) x‖ ^ 2)
      (∑' x, (u x + s * g x + s * G) * ‖M (ψ k) x‖ ^ 2) := by
    refine hasSum_potential_map (v := fun x ↦ u x + s * g x + s * G)
      (v' := fun x ↦ u x - s * g x + s * G) hC (fun x y hxy ↦ ?_)
      (χ := M ((lam k : ℂ) • ψ k - S (ψ k)) +
        mulOp (fun x ↦ 1 * (s * g x) + s * G) (2 * (s * G)) (fun x ↦ hsG 1 x (by simp)) (M (ψ k)))
      (fun x ↦ ?_) hS₂.hasSum
    · rw [hCu x y hxy, hCg x y hxy]
      ring
    · have h3 := h.eigen k x
      rw [← hS] at h3
      change (Real.sin (θ x) : ℂ) * ((lam k : ℂ) * ψ k x - S (ψ k) x) +
        ((1 * (s * g x) + s * G : ℝ) : ℂ) * ((Real.sin (θ x) : ℂ) * ψ k x) =
          ((u x + s * g x + s * G : ℝ) : ℂ) * ((Real.sin (θ x) : ℂ) * ψ k x)
      generalize (Real.sin (θ x) : ℂ) = c
      push_cast
      linear_combination -c * h3
  refine ⟨_, _, hS₁.hasSum, h2, ?_⟩
  -- the bounded part
  have hθδ : ∀ i x y, T i (ketL2 y) x ≠ 0 → |θ x - θ y| = Real.pi * δ i / (4 * G) :=
    fun i x y hxy ↦ by
      rw [← hδ i x y hxy, hθ]
      dsimp only
      rw [show Real.pi * (G - g x) / (4 * G) - Real.pi * (G - g y) / (4 * G) =
        -(Real.pi / (4 * G) * (g x - g y)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by positivity)]
      ring
  have hTsum : (⟪P (ψ k), (∑ i, T i) (P (ψ k))⟫_ℂ).re +
      (⟪C (M (ψ k)), (∑ i, T i) (C (M (ψ k)))⟫_ℂ).re =
        ∑ i, Real.cos (Real.pi * δ i / (4 * G)) * (⟪ψ k, T i (ψ k)⟫_ℂ).re := by
    have h3 : (∑ i, T i) (C (M (ψ k))) = C ((∑ i, T i) (M (ψ k))) :=
      (DFunLike.congr_fun hCT.eq (M (ψ k))).symm
    rw [h3, hC, hP, hM, inner_mulOp_comm, inner_mulOp_comm, ← Complex.add_re, ← inner_add_right]
    simp only [_root_.sum_apply, map_sum]
    rw [← Finset.sum_add_distrib, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulOp_cos_add_mulOp_sin (hθδ i), inner_smul_right, Complex.re_ofReal_mul]
  have hTk : (⟪ψ k, (∑ i, T i) (ψ k)⟫_ℂ).re = ∑ i, (⟪ψ k, T i (ψ k)⟫_ℂ).re := by
    rw [_root_.sum_apply, inner_sum, Complex.re_sum]
  have hTle : ∑ i, Real.cos (Real.pi * δ i / (4 * G)) * (⟪ψ k, T i (ψ k)⟫_ℂ).re ≤
      ∑ i, (⟪ψ k, T i (ψ k)⟫_ℂ).re +
        ∑ i, ‖T i‖ * (1 - Real.cos (Real.pi * δ i / (4 * G))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h3 := abs_re_inner_le (T i) (ψ k)
    rw [hψ1, one_pow, mul_one] at h3
    have h4 := (abs_le.1 h3).1
    nlinarith [Real.cos_le_one (Real.pi * δ i / (4 * G))]
  -- the potential
  have hpot : ∑' x, (u x - s * g x + s * G) * ‖P (ψ k) x‖ ^ 2 +
      ∑' x, (u x + s * g x + s * G) * ‖M (ψ k) x‖ ^ 2 ≤
        lam k - (⟪ψ k, (∑ i, T i) (ψ k)⟫_ℂ).re + s * G -
          s * ∑' x, g x ^ 2 / G * ‖ψ k x‖ ^ 2 := by
    have hg2 : ∀ x, |g x ^ 2 / G| ≤ G := fun x ↦ by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hG, ← sq_abs, sq]
      exact mul_le_mul (hg x) (hg x) (abs_nonneg _) hG.le
    have h3 := ((hU.add (hN.mul_left (s * G))).sub
      ((summable_mul_of_bounded hg2 (ψ k)).hasSum.mul_left s))
    rw [mul_one] at h3
    refine hasSum_le (fun x ↦ ?_) (hS₁.hasSum.add hS₂.hasSum) h3
    rw [hnP, hnM]
    have h4 := Real.sin_sq_add_cos_sq (θ x)
    have h5 : Real.cos (θ x) ^ 2 - Real.sin (θ x) ^ 2 = Real.sin (Real.pi * g x / (2 * G)) := by
      rw [← Real.cos_two_mul', ← Real.cos_pi_div_two_sub, hθ]
      congr 1
      field_simp
      ring
    have h6 := sq_div_le_mul_sin hG (hg x)
    rw [← h5] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hs (sq_nonneg ‖ψ k x‖))
    nlinarith [congrArg (fun c ↦ c * ((u x + s * G) * ‖ψ k x‖ ^ 2)) h4]
  rw [hTk] at hpot
  linarith

/-- The mean of a bounded function is a convergent sum. -/
theorem hasSum_mean {f : Z → ℝ} (hp : ∀ k, 0 ≤ p k) (hps : Summable p) (hψ1 : ∀ k, ‖ψ k‖ = 1)
    (hf : ∀ x, |f x| ≤ G) :
    HasSum (fun k ↦ p k * ∑' x, f x * ‖ψ k x‖ ^ 2) (configMean p ψ f) := by
  refine (Summable.of_norm_bounded (hps.mul_right G) fun k ↦ ?_).hasSum
  rw [norm_mul, Real.norm_of_nonneg (hp k), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((abs_tsum_mul_le hf (ψ k)).trans_eq ?_) (hp k)
  rw [hψ1, one_pow, mul_one]

/-- The mean of a finite sum of bounded functions. -/
theorem configMean_sum {J : Type*} [Fintype J] {f : J → Z → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hps : Summable p) (hψ1 : ∀ k, ‖ψ k‖ = 1) (hf : ∀ j x, |f j x| ≤ G) :
    configMean p ψ (fun x ↦ ∑ j, f j x) = ∑ j, configMean p ψ (f j) := by
  have h1 := hasSum_sum (s := Finset.univ) fun j _ ↦ hasSum_mean hp hps hψ1 (hf j)
  rw [← h1.tsum_eq, configMean]
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun j _ ↦ summable_mul_of_bounded (hf j) (ψ k)]
  simp only [Finset.sum_mul]

/-- The partition function at zero field is bounded by that in the field and the order. -/
theorem partition_le_of_field (h : IsThermalFamily u (∑ i, T i) β ψ lam p z)
    (h' : IsThermalFamily (fun x ↦ u x - s * g x) (∑ i, T i) β φ mu q w)
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint (∑ i, T i)) (hβ : 0 < β) (hs : 0 < s)
    (hG : 0 < G) (hg : ∀ x, |g x| ≤ G) {𝓥 : Set ℓ²(Z, ℂ)}
    (hψ𝓥 : ∀ k, ψ k ∈ 𝓥)
    (hφ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪φ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (h𝓥 : ∀ (F : ℝ → ℝ) (hF : ∀ x, |F (g x)| ≤ 1), ∀ χ ∈ 𝓥, mulOp (fun x ↦ F (g x)) 1 hF χ ∈ 𝓥)
    (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) (hC𝓥 : ∀ x ∈ 𝓥, C x ∈ 𝓥)
    (hCT : Commute C (∑ i, T i))
    (hCu : ∀ x y, C (ketL2 y) x ≠ 0 → u x = u y) (hCg : ∀ x y, C (ketL2 y) x ≠ 0 → g x = -g y)
    (hδ : ∀ i x y, T i (ketL2 y) x ≠ 0 → |g x - g y| = δ i) :
    z * Real.exp (-(β * ((∑ i, ‖T i‖ * (1 - Real.cos (Real.pi * δ i / (4 * G)))) + s * G -
        s * configMean p ψ fun x ↦ g x ^ 2 / G))) ≤ 2 * (w * Real.exp (-(β * (s * G)))) := by
  set κ := ∑ i, ‖T i‖ * (1 - Real.cos (Real.pi * δ i / (4 * G))) with hκ
  have hCn : ∀ χ, ‖C χ‖ = ‖χ‖ := fun χ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, hC, ← @norm_eq_sqrt_re_inner ℂ]
  choose e₁ e₂ he₁ he₂ he using h.trial_energy_le hs.le hG hg hC hCT hCu hCg hδ
  set P := mulOp (fun x ↦ Real.cos (Real.pi * (G - g x) / (4 * G))) 1
    (fun _ ↦ Real.abs_cos_le_one _) with hP
  set M := mulOp (fun x ↦ Real.sin (Real.pi * (G - g x) / (4 * G))) 1
    (fun _ ↦ Real.abs_sin_le_one _) with hM
  have hPn : ‖P‖ ≤ 1 := norm_mulOp_le_one _
  have hMn : ‖C * M‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun χ ↦ by
    change ‖C (M χ)‖ ≤ _
    rw [hCn]
    exact M.le_of_opNorm_le (norm_mulOp_le_one _) χ
  have hP𝓥 : ∀ k, P (ψ k) ∈ 𝓥 := fun k ↦
    h𝓥 (fun t ↦ Real.cos (Real.pi * (G - t) / (4 * G))) (fun _ ↦ Real.abs_cos_le_one _) _ (hψ𝓥 k)
  have hM𝓥 : ∀ k, C (M (ψ k)) ∈ 𝓥 := fun k ↦ hC𝓥 _
    (h𝓥 (fun t ↦ Real.sin (Real.pi * (G - t) / (4 * G))) (fun _ ↦ Real.abs_sin_le_one _) _
      (hψ𝓥 k))
  have hu' : ∀ x, 0 ≤ u x - s * g x + s * G := fun x ↦ by
    nlinarith [hu x, mul_le_mul_of_nonneg_left (abs_le.1 (hg x)).2 hs.le]
  have h1 := (h'.add_const (s * G)).sum_exp_neg_energy_le_card hu' hT hβ.le
    (A := fun j : Bool ↦ if j then P else C * M)
    (fun j ↦ by cases j <;> simp [hPn, hMn]) h.orthonormal
    (fun k j ↦ by
      cases j
      · exact hφ _ (hM𝓥 k)
      · exact hφ _ (hP𝓥 k))
    (fun k ↦ by
      rw [Fintype.sum_bool]
      change ‖P (ψ k)‖ ^ 2 + ‖C (M (ψ k))‖ ^ 2 = 1
      rw [hCn]
      refine ((FluxTail.hasSum_norm_sq (P (ψ k))).add (FluxTail.hasSum_norm_sq (M (ψ k)))).unique ?_
      have h2 := FluxTail.hasSum_norm_sq (ψ k)
      rw [h.orthonormal.1, one_pow] at h2
      refine h2.congr_fun fun x ↦ ?_
      rw [hP, hM, mulOp_apply, mulOp_apply, norm_mul, norm_mul, mul_pow, mul_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        ← add_mul, Real.cos_sq_add_sin_sq, one_mul])
    (e := fun k j ↦ if j then e₁ k else e₂ k)
    (fun k j ↦ by
      cases j
      · exact he₂ k
      · exact he₁ k)
    (E := fun k ↦ lam k + (κ + s * G - s * ∑' x, g x ^ 2 / G * ‖ψ k x‖ ^ 2))
    (fun k ↦ by
      rw [Fintype.sum_bool]
      exact he k)
  rw [Fintype.card_bool, Nat.cast_ofNat] at h1
  refine h.mul_exp_neg_le (E := fun k ↦ lam k +
    (κ + s * G - s * ∑' x, g x ^ 2 / G * ‖ψ k x‖ ^ 2)) ?_ h1
  have hg2 : ∀ x, |g x ^ 2 / G| ≤ G := fun x ↦ by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hG, ← sq_abs, sq]
    exact mul_le_mul (hg x) (hg x) (abs_nonneg _) hG.le
  have h2 := (h.hasSum.mul_left (κ + s * G)).sub
    ((hasSum_mean (fun k ↦ (h.weight_pos k).le) h.hasSum.summable h.orthonormal.1 hg2).mul_left s)
  rw [mul_one] at h2
  exact h2.congr_fun fun k ↦ by ring

/-- The partition function in the field is bounded by that at zero field and the mean of `g`. -/
theorem partition_mul_exp_le (h : IsThermalFamily u (∑ i, T i) β ψ lam p z)
    (h' : IsThermalFamily (fun x ↦ u x - s * g x) (∑ i, T i) β φ mu q w)
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint (∑ i, T i)) (hβ : 0 < β) (hg : ∀ x, |g x| ≤ G)
    {𝓥 : Set ℓ²(Z, ℂ)} (hψ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hφ𝓥 : ∀ k, φ k ∈ 𝓥) : w * Real.exp (-(β * (s * configMean q φ g))) ≤ z := by
  have hgsum : ∀ k, HasSum (fun x ↦ g x * ‖φ k x‖ ^ 2) (∑' x, g x * ‖φ k x‖ ^ 2) := fun k ↦
    (summable_mul_of_bounded hg (φ k)).hasSum
  have h1 := h.sum_exp_neg_energy_le_card hu hT hβ.le (J := Unit)
    (A := fun _ ↦ 1) (fun _ ↦ ContinuousLinearMap.norm_id_le) h'.orthonormal
    (fun k _ ↦ hψ _ (hφ𝓥 k))
    (fun k ↦ by simp [h'.orthonormal.1 k])
    (e := fun k _ ↦ mu k - (⟪φ k, (∑ i, T i) (φ k)⟫_ℂ).re + s * ∑' x, g x * ‖φ k x‖ ^ 2)
    (fun k _ ↦ ((h'.hasSum_potential k).add ((hgsum k).mul_left s)).congr_fun fun x ↦ by
      change u x * ‖φ k x‖ ^ 2 = _
      ring)
    (E := fun k ↦ mu k + s * ∑' x, g x * ‖φ k x‖ ^ 2)
    (fun k ↦ by
      rw [Fintype.sum_unique]
      refine le_of_eq ?_
      change mu k - (⟪φ k, (∑ i, T i) (φ k)⟫_ℂ).re + s * ∑' x, g x * ‖φ k x‖ ^ 2 +
        (⟪φ k, (∑ i, T i) (φ k)⟫_ℂ).re = _
      ring)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  refine h'.mul_exp_neg_le (E := fun k ↦ mu k + s * ∑' x, g x * ‖φ k x‖ ^ 2) ?_ h1
  exact ((hasSum_mean (fun k ↦ (h'.weight_pos k).le) h'.hasSum.summable h'.orthonormal.1
    hg).mul_left s).congr_fun fun k ↦ by ring

/-- **Long-range order at zero field implies an order parameter in any field.** Let
`H = u + ∑_i T_i` with `u ≥ 0` and bounded `T_i`, `|g| ≤ G`, and let `T_i` change `g` by exactly
`± δ_i`. Let
`(ψ_k)` and `(φ_l)` be the Gibbs states of `H` and of `H - s g`, `s > 0`, at the inverse
temperature `β`, on a subspace `𝓥` that is preserved by the functions of `g` and by a unitary
symmetry `C` of `H` that changes the sign of `g`. Then
`⟨g⟩_s ≥ ⟨g²⟩_0 / G - κ / s - log 2 / (β s)`, `κ = ∑_i ‖T_i‖ (1 - cos (π δ_i / (4 G)))`. -/
theorem le_configMean_of_field (h : IsThermalFamily u (∑ i, T i) β ψ lam p z)
    (h' : IsThermalFamily (fun x ↦ u x - s * g x) (∑ i, T i) β φ mu q w)
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint (∑ i, T i)) (hβ : 0 < β) (hs : 0 < s)
    (hG : 0 < G) (hg : ∀ x, |g x| ≤ G) {𝓥 : Set ℓ²(Z, ℂ)}
    (hψ𝓥 : ∀ k, ψ k ∈ 𝓥) (hψ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hφ𝓥 : ∀ k, φ k ∈ 𝓥) (hφ : ∀ x ∈ 𝓥, HasSum (fun k ↦ ‖⟪φ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (h𝓥 : ∀ (F : ℝ → ℝ) (hF : ∀ x, |F (g x)| ≤ 1), ∀ χ ∈ 𝓥, mulOp (fun x ↦ F (g x)) 1 hF χ ∈ 𝓥)
    (hC : ∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) (hC𝓥 : ∀ x ∈ 𝓥, C x ∈ 𝓥)
    (hCT : Commute C (∑ i, T i))
    (hCu : ∀ x y, C (ketL2 y) x ≠ 0 → u x = u y) (hCg : ∀ x y, C (ketL2 y) x ≠ 0 → g x = -g y)
    (hδ : ∀ i x y, T i (ketL2 y) x ≠ 0 → |g x - g y| = δ i) :
    configMean p ψ (fun x ↦ g x ^ 2 / G) -
        (∑ i, ‖T i‖ * (1 - Real.cos (Real.pi * δ i / (4 * G)))) / s - Real.log 2 / (β * s) ≤
      configMean q φ g := by
  set κ := ∑ i, ‖T i‖ * (1 - Real.cos (Real.pi * δ i / (4 * G))) with hκ
  have key1 := h.partition_le_of_field h' hu hT hβ hs hG hg hψ𝓥 hφ h𝓥 hC hC𝓥 hCT hCu hCg hδ
  have key2 := h.partition_mul_exp_le h' hu hT hβ hg hψ hφ𝓥
  rw [← hκ] at key1
  -- the logarithms
  have h1 := Real.log_le_log (mul_pos h.pos (Real.exp_pos _)) key1
  have h2 := Real.log_le_log (mul_pos h'.pos (Real.exp_pos _)) key2
  rw [Real.log_mul h.pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul two_ne_zero
    (mul_pos h'.pos (Real.exp_pos _)).ne', Real.log_mul h'.pos.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h1
  rw [Real.log_mul h'.pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  set W := configMean p ψ fun x ↦ g x ^ 2 / G
  set m := configMean q φ g
  have h3 : (W - κ / s - Real.log 2 / (β * s)) * (β * s) = β * s * W - β * κ - Real.log 2 := by
    field_simp
  refine le_of_mul_le_mul_right ?_ (mul_pos hβ hs)
  rw [h3]
  linarith

end IsThermalFamily

end LGT

end
