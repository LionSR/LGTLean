/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TraceLevels

/-!
# The number of low levels from correlations at two times in the ground state

Let `M` be a real symmetric matrix on a finite set, and `e^{tM}` its exponential; `H = -M` is the
Hamiltonian.

* `LGT.GroundStateLevels.card_levels_le`: **if for all vectors `f` orthogonal to `n` given ones
  `⟨f, e^{tM} f⟩ ≤ C_f e^{tκ}` at arbitrarily large times `t`, then at most `n` eigenvalues of `M`,
  with multiplicity, are larger than `κ`.** The number `C_f` may depend on `f` in any way, so it may
  grow with the volume.
* `LGT.GroundStateLevels.twoTime`: for a positive eigenvector `Ω`, `M Ω = l Ω`, `Σ Ω² = 1`, the
  numbers `p_t(x, y) = e^{-tl} Ω_x (e^{tM})_{xy} Ω_y`. Their marginals are `Ω²`
  (`LGT.GroundStateLevels.sum_twoTime`), and if the elements of `M` outside the diagonal are
  nonnegative they are the joint probabilities at the times `0` and `t` of the stationary process of
  the ground state. This is not used here.
* `LGT.GroundStateLevels.card_levels_le_of_twoTime`: **if `Σ p_t(x, y) f x f y ≤ C_f e^{-gt}` at
  arbitrarily large `t`, for all functions `f` with `Σ Ω² s_i f = 0` for `n` given functions `s_i`,
  then at most `n` eigenvalues of `M` are larger than `l - g`.** The functions `s_i` may be the
  indicators of `n` phases. Every vector has the form `f Ω`, since `Ω` is positive.
* `LGT.GroundStateLevels.eigenvalue_le_of_covariance`: **one phase**: if all covariances at two
  times decay with the rate `g`, all eigenvalues of `M` but one are at most `l - g`, so the ground
  state has a gap of at least `g`.

Only the ground state enters, and not the traces of `e^{tM}` as in `LGTLean/Net/TraceLevels.lean`
and `LGTLean/Net/LevelVariance.lean`. So nothing has to be known on the number of all states.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.GroundStateLevels

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}

/-- The exponential in the eigenvectors. -/
theorem exp_smul_eq (hM : M.IsHermitian) (t : ℝ) : NormedSpace.exp (t • M) =
    (hM.eigenvectorUnitary : Matrix X X ℝ) * diagonal (fun i ↦ Real.exp (t * hM.eigenvalues i)) *
      (hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ := by
  set W : (Matrix X X ℝ)ˣ := Unitary.toUnits hM.eigenvectorUnitary with hW
  have h2 : t • M = W * diagonal (fun i ↦ t * hM.eigenvalues i) * (W⁻¹ : (Matrix X X ℝ)ˣ) := by
    have h3 : M = W * diagonal hM.eigenvalues * (W⁻¹ : (Matrix X X ℝ)ˣ) := hM.spectral_theorem
    have h4 : diagonal (fun i ↦ t * hM.eigenvalues i) = t • diagonal hM.eigenvalues := by
      rw [← diagonal_smul]
      rfl
    conv_lhs => rw [h3]
    rw [h4, Matrix.mul_smul, Matrix.smul_mul]
  have h5 : NormedSpace.exp (fun i ↦ t * hM.eigenvalues i) =
      fun i ↦ Real.exp (t * hM.eigenvalues i) := by
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h2, Matrix.exp_units_conj, Matrix.exp_diagonal, h5]
  rfl

theorem transpose_mul_eigenvectorUnitary (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ * (hM.eigenvectorUnitary : Matrix X X ℝ) = 1 :=
  Unitary.coe_star_mul_self hM.eigenvectorUnitary

theorem eigenvectorUnitary_mul_transpose (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix X X ℝ) * (hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ = 1 :=
  Unitary.coe_mul_star_self hM.eigenvectorUnitary

/-- The coefficients of an eigenvector belong to its eigenvalue. -/
theorem eigenvalues_mul_coefficient (hM : M.IsHermitian) {Ω : X → ℝ} {l : ℝ}
    (hΩ : M *ᵥ Ω = l • Ω) (i : X) :
    hM.eigenvalues i * ((hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ *ᵥ Ω) i =
      l * ((hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ *ᵥ Ω) i := by
  set U : Matrix X X ℝ := (hM.eigenvectorUnitary : Matrix X X ℝ) with hU
  have h1 : M = U * diagonal hM.eigenvalues * Uᵀ := hM.spectral_theorem
  have h2 : Uᵀ *ᵥ (M *ᵥ Ω) = diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ Ω) := by
    conv_lhs => rw [h1]
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      transpose_mul_eigenvectorUnitary hM, Matrix.one_mul]
  have h3 := congrFun h2 i
  rw [hΩ, mulVec_smul, mulVec_diagonal] at h3
  exact h3.symm

/-- The quadratic form of the exponential in the eigenvectors. -/
theorem dotProduct_exp_mulVec (hM : M.IsHermitian) (t : ℝ) (f : X → ℝ) :
    f ⬝ᵥ (NormedSpace.exp (t • M) *ᵥ f) = ∑ i, Real.exp (t * hM.eigenvalues i) *
      (((hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ *ᵥ f) i) ^ 2 := by
  rw [exp_smul_eq hM, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal]
  ring

/-- **The number of low levels.** If for all `f` orthogonal to the vectors `K_j` the number
`⟨f, e^{tM} f⟩` is at most `C_f e^{tκ}` at arbitrarily large times, then at most as many eigenvalues
of `M` are larger than `κ` as there are vectors `K_j`. -/
theorem card_levels_le (hM : M.IsHermitian) {ι : Type*} [Fintype ι] (K : ι → X → ℝ) {κ : ℝ}
    (h : ∀ f : X → ℝ, (∀ j, K j ⬝ᵥ f = 0) → ∃ C : ℝ, ∃ᶠ t : ℝ in atTop,
      f ⬝ᵥ (NormedSpace.exp (t • M) *ᵥ f) ≤ C * Real.exp (t * κ)) :
    #{i | κ < hM.eigenvalues i} ≤ Fintype.card ι := by
  classical
  by_contra! hcon
  set U : Matrix X X ℝ := (hM.eigenvectorUnitary : Matrix X X ℝ) with hU
  set B : Finset X := {i | κ < hM.eigenvalues i} with hB
  -- a combination of the low levels that is orthogonal to the given vectors
  set ext : (B → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun c i ↦ if hi : i ∈ B then c ⟨i, hi⟩ else 0
      map_add' := fun c c' ↦ by
        funext i
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a c ↦ by
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp } with hext
  set N : (B → ℝ) →ₗ[ℝ] (ι → ℝ) := (Matrix.of K).mulVecLin ∘ₗ U.mulVecLin ∘ₗ ext with hN
  have hker : LinearMap.ker N ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hcon)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc1 : ∀ j, K j ⬝ᵥ (U *ᵥ ext c) = 0 := fun j ↦ congrFun (LinearMap.mem_ker.1 hc) j
  obtain ⟨C, hC⟩ := h (U *ᵥ ext c) hc1
  have hUU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hM
  have hext1 : ∀ i : B, ext c i = c i := fun i ↦ dite_eq_left i.property
  have hext0 : ∀ i ∉ B, ext c i = 0 := fun i hi ↦ dite_eq_right hi
  obtain ⟨b, hb⟩ : ∃ b : B, c b ≠ 0 := Function.ne_iff.1 hc0
  -- the least of these levels
  obtain ⟨m, hm, hmin⟩ := B.exists_min_image hM.eigenvalues ⟨b, b.property⟩
  have hκ : κ < hM.eigenvalues m := (mem_filter.1 hm).2
  set μ := hM.eigenvalues m with hμ
  set A := ∑ i, (ext c i) ^ 2 with hA
  have hA0 : 0 < A := sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨b, mem_univ _, by
    rw [hext1]
    positivity⟩
  have hlow : ∀ t, 0 ≤ t → A * Real.exp (t * μ) ≤
      (U *ᵥ ext c) ⬝ᵥ (NormedSpace.exp (t • M) *ᵥ (U *ᵥ ext c)) := fun t ht ↦ by
    rw [dotProduct_exp_mulVec hM, ← hU, mulVec_mulVec, hUU, one_mulVec, hA, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ B
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmin i hi) ht)) (sq_nonneg _)
    · rw [hext0 i hi]
      simp
  -- at large times this is too large
  have hlim : Tendsto (fun t : ℝ ↦ A * Real.exp (t * (μ - κ))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.2 hκ))).const_mul_atTop hA0
  obtain ⟨t, ht1, ht2, ht3⟩ := (hC.and_eventually
    ((eventually_ge_atTop 0).and (hlim.eventually (eventually_gt_atTop C)))).exists
  have h1 := (hlow t ht2).trans ht1
  have h2 : Real.exp (t * μ) = Real.exp (t * (μ - κ)) * Real.exp (t * κ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2, ← mul_assoc] at h1
  exact absurd (le_of_mul_le_mul_right h1 (Real.exp_pos _)) (not_le.2 ht3)

/-! ### The process of the ground state -/

/-- The numbers `e^{-tl} Ω_x (e^{tM})_{xy} Ω_y`. -/
def twoTime (M : Matrix X X ℝ) (Ω : X → ℝ) (l t : ℝ) (x y : X) : ℝ :=
  Real.exp (-(t * l)) * (Ω x * NormedSpace.exp (t • M) x y * Ω y)

/-- The quadratic form of `f Ω` in these numbers. -/
theorem sum_twoTime_mul (M : Matrix X X ℝ) (Ω : X → ℝ) (l t : ℝ) (f f' : X → ℝ) :
    ∑ x, ∑ y, twoTime M Ω l t x y * (f x * f' y) = Real.exp (-(t * l)) *
      ((fun x ↦ f x * Ω x) ⬝ᵥ (NormedSpace.exp (t • M) *ᵥ fun y ↦ f' y * Ω y)) := by
  simp only [twoTime, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- The exponential on an eigenvector. -/
theorem exp_mulVec_eigenvector (hM : M.IsHermitian) {Ω : X → ℝ} {l : ℝ} (hΩ : M *ᵥ Ω = l • Ω)
    (t : ℝ) : NormedSpace.exp (t • M) *ᵥ Ω = Real.exp (t * l) • Ω := by
  set U : Matrix X X ℝ := (hM.eigenvectorUnitary : Matrix X X ℝ) with hU
  have h1 : diagonal (fun i ↦ Real.exp (t * hM.eigenvalues i)) *ᵥ (Uᵀ *ᵥ Ω) =
      Real.exp (t * l) • (Uᵀ *ᵥ Ω) := funext fun i ↦ by
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : (Uᵀ *ᵥ Ω) i = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [mul_right_cancel₀ h0 (eigenvalues_mul_coefficient hM hΩ i)]
  rw [exp_smul_eq hM, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_smul, mulVec_mulVec,
    eigenvectorUnitary_mul_transpose hM, one_mulVec]

/-- **The marginals are `Ω²`.** -/
theorem sum_twoTime (hM : M.IsHermitian) {Ω : X → ℝ} {l : ℝ} (hΩ : M *ᵥ Ω = l • Ω) (t : ℝ) (x : X) :
    ∑ y, twoTime M Ω l t x y = Ω x ^ 2 := by
  have h1 : ∑ y, NormedSpace.exp (t • M) x y * Ω y = Real.exp (t * l) * Ω x :=
    congrFun (exp_mulVec_eigenvector hM hΩ t) x
  have h2 : Real.exp (-(t * l)) * Real.exp (t * l) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ∑ y, twoTime M Ω l t x y =
      Real.exp (-(t * l)) * (Ω x * ∑ y, NormedSpace.exp (t • M) x y * Ω y) := by
        simp only [twoTime, mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
    _ = _ := by rw [h1]; linear_combination Ω x ^ 2 * h2

/-- **The number of low levels from two times in the ground state**, with `n` phases. -/
theorem card_levels_le_of_twoTime (hM : M.IsHermitian) {Ω : X → ℝ} (hΩ : ∀ x, 0 < Ω x) {l g : ℝ}
    {ι : Type*} [Fintype ι] (s : ι → X → ℝ)
    (h : ∀ f : X → ℝ, (∀ j, ∑ x, Ω x ^ 2 * (s j x * f x) = 0) → ∃ C : ℝ, ∃ᶠ t : ℝ in atTop,
      ∑ x, ∑ y, twoTime M Ω l t x y * (f x * f y) ≤ C * Real.exp (-(g * t))) :
    #{i | l - g < hM.eigenvalues i} ≤ Fintype.card ι := by
  refine card_levels_le hM (fun j x ↦ Ω x * s j x) fun ψ hψ ↦ ?_
  have h1 : (fun x ↦ ψ x / Ω x * Ω x) = ψ := funext fun x ↦ div_mul_cancel₀ _ (hΩ x).ne'
  obtain ⟨C, hC⟩ := h (fun x ↦ ψ x / Ω x) fun j ↦ by
    rw [← hψ j, dotProduct]
    refine sum_congr rfl fun x _ ↦ ?_
    have := (hΩ x).ne'
    field_simp
  refine ⟨C, hC.mono fun t ht ↦ ?_⟩
  rw [sum_twoTime_mul, h1] at ht
  have h2 : Real.exp (t * (l - g)) = Real.exp (t * l) * Real.exp (-(g * t)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (t * l) * Real.exp (-(t * l)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_left ht (Real.exp_pos (t * l)).le
  rw [← mul_assoc, h3, one_mul] at h4
  rw [h2]
  linarith

/-- The eigenvalue of a positive eigenvector is in the list of the eigenvalues. -/
theorem exists_eigenvalue_eq [Nonempty X] (hM : M.IsHermitian) {Ω : X → ℝ} (hΩ : ∀ x, 0 < Ω x)
    {l : ℝ} (hl : M *ᵥ Ω = l • Ω) : ∃ i, hM.eigenvalues i = l := by
  by_contra! h0
  have h2 : (hM.eigenvectorUnitary : Matrix X X ℝ)ᵀ *ᵥ Ω = 0 := funext fun i ↦ by
    by_contra h3
    exact h0 i (mul_right_cancel₀ h3 (eigenvalues_mul_coefficient hM hl i))
  have h3 := congrArg (fun v ↦ (hM.eigenvectorUnitary : Matrix X X ℝ) *ᵥ v) h2
  simp only [mulVec_mulVec, eigenvectorUnitary_mul_transpose hM, one_mulVec, mulVec_zero] at h3
  exact (hΩ (Classical.arbitrary X)).ne' (congrFun h3 _)

/-- **A gap from the decay of covariances at two times in the ground state.** If for every function
`f` the covariance of `f` at the times `0` and `t` is at most `C_f e^{-gt}` at arbitrarily large
`t`, then at most one eigenvalue of `M` is larger than `l - g`; and `l` is one, if `g > 0`. -/
theorem eigenvalue_le_of_covariance (hM : M.IsHermitian) {Ω : X → ℝ} (hΩ : ∀ x, 0 < Ω x)
    {l g : ℝ} (hg : 0 < g) (hl : M *ᵥ Ω = l • Ω) [Nonempty X]
    (h : ∀ f : X → ℝ, ∃ C : ℝ, ∃ᶠ t : ℝ in atTop,
      ∑ x, ∑ y, twoTime M Ω l t x y * (f x * f y) - (∑ x, Ω x ^ 2 * f x) ^ 2 ≤
        C * Real.exp (-(g * t))) :
    ∃ i₀, hM.eigenvalues i₀ = l ∧ ∀ i ≠ i₀, hM.eigenvalues i ≤ l - g := by
  have h1 := card_levels_le_of_twoTime hM hΩ (l := l) (g := g) (fun (_ : Unit) _ ↦ 1) fun f hf ↦ by
    obtain ⟨C, hC⟩ := h f
    refine ⟨C, hC.mono fun t ht ↦ ?_⟩
    have h2 := hf ()
    simp only [one_mul] at h2
    rwa [h2, zero_pow two_ne_zero, sub_zero] at ht
  rw [Fintype.card_unit, card_le_one] at h1
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq hM hΩ hl
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra! h3
  exact hi (h1 i (mem_filter.2 ⟨mem_univ _, h3⟩) i₀ (mem_filter.2 ⟨mem_univ _, by linarith⟩))

end LGT.GroundStateLevels

end
