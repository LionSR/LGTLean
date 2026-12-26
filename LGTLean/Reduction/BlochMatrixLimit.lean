/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochLimit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Matrices of Fourier sums on larger and larger tori

Let `S_i(k)` and `Y_i(k)` be matrices of a fixed size whose elements are Fourier sums on the tori of
the periods `P_i → ∞`, of numbers that decay exponentially and converge
(`LGT.eventually_norm_torusSum_sub_le`). If `|v| ≤ 8 |S_i(k) v|` for all `i`, `k` and `v`, then the
matrices `N_i(k)` with `S_i(k) N_i(k) = Y_i(k)` converge, uniformly on a strip around the real
momenta, to one matrix `F(k)`, which is holomorphic in the strip (`LGT.exists_matrix_limit`). For
matrices of the size one this is `LGT.exists_dispersion_limit`.

The norm of a vector is the largest absolute value of its components.
-/

open Finset Filter Matrix Topology

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q]

theorem norm_mulVec_le_of_entries {A : Matrix Q Q ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ q q', ‖A q q'‖ ≤ δ) (v : Q → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card Q * δ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q ↦ ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ δ * ‖v‖)
    fun q' _ ↦ ?_).trans_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (hA q q') (norm_le_pi_norm v q') (norm_nonneg _) hδ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

variable [DecidableEq Q]

/-- A matrix close to a multiple of the identity is bounded from below. -/
theorem le_norm_mulVec_of_entries {A : Matrix Q Q ℂ} {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ q q', ‖A q q' - if q = q' then z else 0‖ ≤ δ) (v : Q → ℂ) :
    (‖z‖ - Fintype.card Q * δ) * ‖v‖ ≤ ‖A *ᵥ v‖ := by
  have h1 := norm_mulVec_le_of_entries (A := A - z • 1) hδ (fun q q' ↦ by
    simpa [Matrix.one_apply] using hA q q') v
  rw [sub_mulVec, smul_mulVec, one_mulVec] at h1
  have h2 := norm_le_norm_add_norm_sub' (z • v) (A *ᵥ v)
  rw [norm_sub_rev, norm_smul] at h2
  linarith

/-- A matrix that is bounded from below is invertible. -/
theorem isUnit_det_of_le_norm_mulVec {A : Matrix Q Q ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖A *ᵥ v‖) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v
  rw [hv0, norm_zero] at h1
  exact hv (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc))

omit [DecidableEq Q] in
/-- The columns of a product with a matrix that is bounded from below. -/
theorem norm_entry_le_of_mul {A N Y : Matrix Q Q ℂ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h : ∀ v, c * ‖v‖ ≤ ‖A *ᵥ v‖) (hN : A * N = Y) (hY : ∀ q q', ‖Y q q'‖ ≤ M) (q q' : Q) :
    ‖N q q'‖ ≤ M / c := by
  have h1 : A *ᵥ (fun p ↦ N p q') = fun p ↦ Y p q' := by
    rw [← hN]
    rfl
  have h2 := h fun p ↦ N p q'
  rw [h1] at h2
  have h3 : ‖fun p ↦ Y p q'‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).2 fun p ↦ hY p q'
  rw [le_div_iff₀ hc]
  have h4 : ‖N q q'‖ ≤ ‖fun p ↦ N p q'‖ := norm_le_pi_norm (fun p ↦ N p q') q
  nlinarith

/-- The determinant of a matrix with differentiable elements. -/
theorem differentiableOn_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix Q Q ℂ} {s : Set E} (h : ∀ q q', DifferentiableOn ℂ (fun k ↦ A k q q') s) :
    DifferentiableOn ℂ (fun k ↦ (A k).det) s := by
  simp only [Matrix.det_apply']
  have h1 : ∀ (σ : Equiv.Perm Q) (u : Finset Q),
      DifferentiableOn ℂ (fun k ↦ ∏ q ∈ u, A k (σ q) q) s := fun σ u ↦ by
    induction u using Finset.induction_on with
    | empty => simpa using differentiableOn_const (1 : ℂ)
    | insert q u hq ih =>
      simp only [Finset.prod_insert hq]
      exact (h _ _).fun_mul ih
  exact DifferentiableOn.fun_sum fun σ _ ↦ (h1 σ _).const_mul _

/-- The inverse of a matrix with differentiable elements. -/
theorem differentiableOn_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → Matrix Q Q ℂ} {s : Set E} (h : ∀ q q', DifferentiableOn ℂ (fun k ↦ A k q q') s)
    (h0 : ∀ k ∈ s, IsUnit (A k).det) (q q' : Q) :
    DifferentiableOn ℂ (fun k ↦ (A k)⁻¹ q q') s := by
  have h1 : ∀ k, (A k)⁻¹ q q' = (A k).det⁻¹ * ((A k).updateRow q' (Pi.single q 1)).det := fun k ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [h1]
  refine ((differentiableOn_det h).fun_inv fun k hk ↦ (h0 k hk).ne_zero).fun_mul
    (differentiableOn_det fun p p' ↦ ?_)
  by_cases hp : p = q'
  · subst hp
    simp only [Matrix.updateRow_self]
    exact differentiableOn_const _
  · simp only [Matrix.updateRow_ne hp]
    exact h p p'

section Limit

variable {D : ℕ} {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)]
  {s h : I → Q → Q → (Fin D → ℤ) → ℂ} {s₀ h₀ : Q → Q → (Fin D → ℤ) → ℂ} {C M : ℝ}

omit [DecidableEq Q] in
/-- **Matrices of Fourier sums converge uniformly on a strip**, and so do the solutions `N` of the
linear equations `S_i(k) N = Y_i(k)`. -/
theorem exists_matrix_limit [l.NeBot] (hP : Tendsto P l atTop) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ i q q' (w : Fin D → ZMod (P i)),
      ‖s i q q' (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hh : ∀ i q q' (w : Fin D → ZMod (P i)),
      ‖h i q q' (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))))
    (hs₀ : ∀ q q' z, Tendsto (fun i ↦ s i q q' z) l (𝓝 (s₀ q q' z)))
    (hh₀ : ∀ q q' z, Tendsto (fun i ↦ h i q q' z) l (𝓝 (h₀ q q' z)))
    (hlow : ∀ i k, ∑ μ, |(k μ).im| ≤ 1 / 16 → ∀ v : Q → ℂ,
      1 / 8 * ‖v‖ ≤ ‖Matrix.of (fun q q' ↦ torusSum (P := P i) (s i q q') k) *ᵥ v‖)
    (hup : ∀ i k, ∑ μ, |(k μ).im| ≤ 1 / 16 → ∀ q q', ‖torusSum (P := P i) (h i q q') k‖ ≤ M) :
    ∃ F : (Fin D → ℂ) → Matrix Q Q ℂ,
      (∀ q q', DifferentiableOn ℂ (fun k ↦ F k q q') (momentumStrip (1 / 16))) ∧
      (∀ k (n : Fin D → ℤ), F (fun μ ↦ k μ + 2 * Real.pi * n μ) = F k) ∧
      (∀ k ∈ momentumStrip (1 / 16), ∀ q q', ‖F k q q'‖ ≤ 8 * M) ∧
      ∀ δ > 0, ∀ᶠ i in l, ∀ k ∈ momentumStrip (1 / 16), ∀ N : Matrix Q Q ℂ,
        Matrix.of (fun q q' ↦ torusSum (P := P i) (s i q q') k) * N =
          Matrix.of (fun q q' ↦ torusSum (P := P i) (h i q q') k) →
        ∀ q q', ‖(N - F k) q q'‖ ≤ δ := by
  classical
  set n : ℝ := (Fintype.card Q : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have us := fun (δ : ℝ) (hδ : 0 < δ) ↦ eventually_all.2 fun q ↦ eventually_all.2 fun q' ↦
    eventually_norm_torusSum_sub_le hP (fun i ↦ hs i q q') (hs₀ q q') hδ
  have uh := fun (δ : ℝ) (hδ : 0 < δ) ↦ eventually_all.2 fun q ↦ eventually_all.2 fun q' ↦
    eventually_norm_torusSum_sub_le hP (fun i ↦ hh i q q') (hh₀ q q') hδ
  let S : (Fin D → ℂ) → Matrix Q Q ℂ := fun k ↦ .of fun q q' ↦ latticeSum (s₀ q q') k
  let Y : (Fin D → ℂ) → Matrix Q Q ℂ := fun k ↦ .of fun q q' ↦ latticeSum (h₀ q q') k
  have hlow₀ : ∀ k ∈ momentumStrip (1 / 16), ∀ v, 1 / 8 * ‖v‖ ≤ ‖S k *ᵥ v‖ := fun k hk v ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨i, hi⟩ := (us (δ / (n * ‖v‖ + 1)) (by positivity)).exists
    have h1 := norm_mulVec_le_of_entries (A := Matrix.of
      (fun q q' ↦ torusSum (P := P i) (s i q q') k) - S k) (by positivity)
      (fun q q' ↦ hi q q' k (le_of_lt hk)) v
    have h2 := hlow i k (le_of_lt hk) v
    rw [sub_mulVec] at h1
    have h3 := norm_le_norm_add_norm_sub (S k *ᵥ v)
      (Matrix.of (fun q q' ↦ torusSum (P := P i) (s i q q') k) *ᵥ v)
    rw [norm_sub_rev] at h3
    have h4 : n * (δ / (n * ‖v‖ + 1)) * ‖v‖ ≤ δ := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    linarith
  have hup₀ : ∀ k ∈ momentumStrip (1 / 16), ∀ q q', ‖Y k q q'‖ ≤ M := fun k hk q q' ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨i, hi⟩ := (uh δ hδ).exists
    have h1 := norm_le_norm_add_norm_sub' (latticeSum (h₀ q q') k)
      (torusSum (P := P i) (h i q q') k)
    have h2 := hi q q' k (le_of_lt hk)
    have h3 := hup i k (le_of_lt hk) q q'
    rw [norm_sub_rev] at h1
    change ‖latticeSum (h₀ q q') k‖ ≤ _
    linarith
  have hunit : ∀ k ∈ momentumStrip (1 / 16), IsUnit (S k).det := fun k hk ↦
    isUnit_det_of_le_norm_mulVec (by norm_num) (hlow₀ k hk)
  have hSF : ∀ k ∈ momentumStrip (1 / 16), S k * ((S k)⁻¹ * Y k) = Y k := fun k hk ↦
    Matrix.mul_nonsing_inv_cancel_left _ _ (hunit k hk)
  have hF : ∀ k ∈ momentumStrip (1 / 16), ∀ q q', ‖((S k)⁻¹ * Y k) q q'‖ ≤ 8 * M :=
    fun k hk q q' ↦ (norm_entry_le_of_mul (by norm_num) hM (hlow₀ k hk) (hSF k hk) (hup₀ k hk)
      q q').trans (le_of_eq (by ring))
  refine ⟨fun k ↦ (S k)⁻¹ * Y k, fun q q' ↦ ?_, fun k m ↦ ?_, hF, fun δ hδ ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun p _ ↦ (differentiableOn_inv (fun p p' ↦
      differentiableOn_latticeSum hC (norm_le_of_tendsto_decay hP (fun i ↦ hs i p p') (hs₀ p p')))
      hunit q p).fun_mul
        (differentiableOn_latticeSum hC
          (norm_le_of_tendsto_decay hP (fun i ↦ hh i p q') (hh₀ p q')))
  · simp only [S, Y, latticeSum_add_two_pi]
  · have hδ' : 0 < δ / (8 * (1 + n * (8 * M))) := by positivity
    filter_upwards [us _ hδ', uh _ hδ'] with i h1 h2 k hk N hN q q'
    have h3 := hlow i k (le_of_lt hk)
    set Sᵢ := Matrix.of (fun q q' ↦ torusSum (P := P i) (s i q q') k) with hSᵢ
    set Yᵢ := Matrix.of (fun q q' ↦ torusSum (P := P i) (h i q q') k) with hYᵢ
    set δ' := δ / (8 * (1 + n * (8 * M))) with hδ'e
    have h4 : Sᵢ * (N - (S k)⁻¹ * Y k) = (Yᵢ - Y k) - (Sᵢ - S k) * ((S k)⁻¹ * Y k) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hN, hSF k hk]
      abel
    refine (norm_entry_le_of_mul (c := 1 / 8) (M := δ' * (1 + n * (8 * M))) (by norm_num)
      (by positivity) h3 h4 (fun p p' ↦ ?_) q q').trans (le_of_eq ?_)
    · rw [Matrix.sub_apply]
      have h5 : ‖((Sᵢ - S k) * ((S k)⁻¹ * Y k)) p p'‖ ≤ n * (δ' * (8 * M)) := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ δ' * (8 * M))
          fun r _ ↦ ?_).trans_eq ?_)
        · rw [norm_mul]
          exact mul_le_mul (h1 p r k (le_of_lt hk)) (hF k hk r p') (norm_nonneg _) hδ'.le
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h6 : ‖(Yᵢ - Y k) p p'‖ ≤ δ' := h2 p p' k (le_of_lt hk)
      refine (norm_sub_le _ _).trans ?_
      linarith
    · rw [hδ'e]
      field_simp

end Limit

omit [DecidableEq Q] in
/-- **The bounds for the Fourier sums of two families of vectors** on the torus, with several
vectors at each point: `g_{(x, q)}` with almost orthogonal members and `y_{(x, q)}` with small matrix
elements. -/
theorem torusSum_pair_bounds [DecidableEq Q] {D P : ℕ} [NeZero P] [Fact (1 < P)] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g y : (Fin D → ZMod P) × Q → H}
    {p : (Fin D → ℤ) → Fin D → ZMod P} (hp : ∀ w, p (minRep w) = w + p 0) {ζ : ℂ} {η K : ℝ}
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hζ : 1 / 2 ≤ ‖ζ‖) (hg : ∀ i, ‖g i‖ ≤ 2)
    (hηN : Fintype.card Q * (η * distanceSum D (1 / 8)) ≤ 1 / 8)
    (h1 : ∀ i j, ‖inner ℂ (g i) (g j) - if i = j then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
      η * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist i.1 j.1)))
    (h2 : ∀ i j, ‖inner ℂ (g i) (y j)‖ ≤
      K * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist i.1 j.1))) :
    (∀ q q' (w : Fin D → ZMod P), ‖inner ℂ (g (p 0, q)) (g (p (minRep w), q'))‖ ≤
      (4 + η + K) * Real.exp (-(1 / 8 * intNorm (minRep w)))) ∧
    (∀ q q' (w : Fin D → ZMod P), ‖inner ℂ (g (p 0, q)) (y (p (minRep w), q'))‖ ≤
      (4 + η + K) * Real.exp (-(1 / 8 * intNorm (minRep w)))) ∧
    (∀ k : Fin D → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 → ∀ v : Q → ℂ, 1 / 8 * ‖v‖ ≤
      ‖Matrix.of (fun q q' ↦
        torusSum (P := P) (fun z ↦ inner ℂ (g (p 0, q)) (g (p z, q'))) k) *ᵥ v‖) ∧
    ∀ k : Fin D → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 16 → ∀ q q',
      ‖torusSum (P := P) (fun z ↦ inner ℂ (g (p 0, q)) (y (p z, q'))) k‖ ≤
        K * distanceSum D (1 / 8) := by
  have hd : ∀ w, (hypercubicNeighbours P D).dist (p 0) (w + p 0) =
      (hypercubicNeighbours P D).dist w 0 := fun w ↦ by
    have h := dist_hypercubicNeighbours_add 0 w (p 0)
    rw [zero_add] at h
    rw [h, SimpleGraph.dist_comm]
  have h3 : ∀ q q' (w : Fin D → ZMod P), ‖inner ℂ (g (p 0, q)) (g (p (minRep w), q')) -
      if w = 0 then (if q = q' then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0) else 0‖ ≤
        η * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)) := fun q q' w ↦ by
    have h := h1 (p 0, q) (w + p 0, q')
    rw [hd] at h
    rw [hp, ← ite_and]
    have h4 : (((p 0, q) : (Fin D → ZMod P) × Q) = (w + p 0, q')) ↔ (w = 0 ∧ q = q') := by
      rw [Prod.mk.injEq, eq_comm, add_eq_right]
    simpa only [h4] using h
  have h4 : ∀ q q' (w : Fin D → ZMod P), ‖inner ℂ (g (p 0, q)) (y (p (minRep w), q')) -
      if w = 0 then (0 : ℂ) else 0‖ ≤
        K * Real.exp (-(1 / 4 * (hypercubicNeighbours P D).dist w 0)) := fun q q' w ↦ by
    have h := h2 (p 0, q) (w + p 0, q')
    rw [hd] at h
    rw [hp, ite_self, sub_zero]
    exact h
  have hD : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun r ↦ by positivity
  refine ⟨fun q q' w ↦ ?_, fun q q' w ↦ ?_, fun k hk v ↦ ?_, fun k hk q q' ↦ ?_⟩
  · by_cases hw : w = 0
    · subst hw
      have h5 : intNorm (minRep (0 : Fin D → ZMod P)) = 0 := by
        rw [intNorm, norm_eq_zero]
        exact funext fun j ↦ by simp [minRep]
      rw [h5, mul_zero, neg_zero, Real.exp_zero, mul_one]
      refine (norm_inner_le_norm _ _).trans
        ((mul_le_mul (hg _) (hg _) (norm_nonneg _) zero_le_two).trans (by linarith))
    · have h5 := h3 q q' w
      rw [ite_eq_right hw, sub_zero] at h5
      exact h5.trans (mul_le_mul (by linarith) (exp_neg_dist_le w) (Real.exp_pos _).le
        (by linarith))
  · have h5 := h4 q q' w
    rw [ite_self, sub_zero] at h5
    exact h5.trans (mul_le_mul (by linarith) (exp_neg_dist_le w) (Real.exp_pos _).le
      (by linarith))
  · have h5 := le_norm_mulVec_of_entries (z := ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (mul_nonneg hη hD)
      (fun q q' ↦ norm_torusSum_sub_le (P := P)
        (f := fun z ↦ inner ℂ (g (p 0, q)) (g (p z, q'))) hη (h3 q q') hk) v
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)).trans h5
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · have h5 := norm_torusSum_sub_le (P := P) (f := fun z ↦ inner ℂ (g (p 0, q)) (y (p z, q')))
      hK (h4 q q') hk
    rwa [sub_zero] at h5

section Hermitian

variable {I : Type*} {l : Filter I}

/-- Similar matrices have the same characteristic polynomial. -/
theorem charpoly_inv_mul_mul {A N : Matrix Q Q ℂ} (hA : IsUnit A.det) :
    (A⁻¹ * N * A).charpoly = N.charpoly := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).2 hA
  exact Matrix.charpoly_units_conj' u N

/-- **A limit of matrices that are similar to bounded Hermitian matrices** has the characteristic
polynomial of a Hermitian matrix `N`, which is a limit of the Hermitian matrices along an
ultrafilter. -/
theorem exists_hermitian_limit [l.NeBot] {N A : I → Matrix Q Q ℂ} {M : Matrix Q Q ℂ} {R : ℝ}
    (hN : ∀ i, (N i).IsHermitian) (hR : ∀ i q q', ‖N i q q'‖ ≤ R) (hA : ∀ i, IsUnit (A i).det)
    (hM : Tendsto (fun i ↦ (A i)⁻¹ * N i * A i) l (𝓝 M)) :
    ∃ (U : Ultrafilter I) (N₀ : Matrix Q Q ℂ), ↑U ≤ l ∧ Tendsto N U (𝓝 N₀) ∧ N₀.IsHermitian ∧
      N₀.charpoly = M.charpoly := by
  let U := Ultrafilter.of l
  have hU : ↑U ≤ l := Ultrafilter.of_le l
  have h1 : ∀ q q', ∃ x, Tendsto (fun i ↦ N i q q') U (𝓝 x) := fun q q' ↦ by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds
      (U.map fun i ↦ N i q q') (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa using hR i q q')))
    exact ⟨x, hx⟩
  choose x hx using h1
  have h2 : Tendsto N U (𝓝 (Matrix.of x)) :=
    tendsto_pi_nhds.2 fun q ↦ tendsto_pi_nhds.2 fun q' ↦ hx q q'
  refine ⟨U, .of x, hU, h2, ?_, ?_⟩
  · ext q q'
    refine tendsto_nhds_unique (((continuous_star.tendsto _).comp (hx q' q)).congr fun i ↦ ?_)
      (hx q q')
    exact (hN i).apply q q'
  · refine Polynomial.funext fun z ↦ ?_
    have h3 : ∀ B : Matrix Q Q ℂ, B.charpoly.eval z = (Matrix.scalar Q z - B).det := fun B ↦
      Matrix.eval_charpoly B z
    have h4 : Continuous fun B : Matrix Q Q ℂ ↦ (Matrix.scalar Q z - B).det := by fun_prop
    rw [h3, h3]
    refine tendsto_nhds_unique ((h4.tendsto _).comp h2)
      (((h4.tendsto _).comp (hM.mono_left hU)).congr fun i ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, ← h3, ← h3, charpoly_inv_mul_mul (hA i)]

/-- The spectrum depends only on the characteristic polynomial. -/
theorem spectrum_eq_of_charpoly_eq {M N : Matrix Q Q ℂ} (h : N.charpoly = M.charpoly) :
    spectrum ℂ N = spectrum ℂ M := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, h]

end Hermitian

end LGT

end
