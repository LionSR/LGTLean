/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuadraticSampling
import LGTLean.Reduction.BlochMatrixLimit

/-!
# The quadratic rise of a level at the scale of the momentum spacing

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

Let `t i` be symmetric translation invariant matrices on tori of period `P i`, whose Bloch matrices,
minus numbers `e i`, are bounded in a complex strip uniformly in `i` and Hermitian at real momenta.
Let their ordered eigenvalues `G i k` at the torus momenta converge to continuous functions `F k`,
and let the level `F · j` be simple at zero. If `(F (s v) j - F 0 j) / s² → a` as `s → 0⁺`, and
`r i → 0⁺`, `u i → v` with torus momenta `r i • u i`, then

    (G i (r i • u i) j - G i 0 j) / r i² → a.

No rate for the convergence `G i 0 → F 0` is assumed. By symmetry the Bloch matrix at `-k` is the
transpose of that at `k`, so the characteristic determinants are even on lines through zero, and
their quadratic coefficients are controlled by the uniform bound in a disc.

## Main results

* `LGT.tendsto_blochLevel_div_sq`, `LGT.blochMatrix_neg`.
-/

open Filter Matrix Metric Set Topology

noncomputable section

namespace LGT

variable {D L : ℕ} {Q : Type*}

/-- A natural multiple of a momentum of the torus is a momentum of the torus. -/
theorem IsTorusMomentum.nat_mul {k : Fin D → ℝ}
    (hk : IsTorusMomentum L (fun μ ↦ k μ)) (n : ℕ) :
    IsTorusMomentum L (fun μ ↦ (((n : ℝ) • k) μ : ℂ)) := by
  obtain ⟨χ, hχ⟩ := hk
  refine ⟨n • χ, fun μ ↦ ?_⟩
  rw [AddChar.nsmul_apply, hχ, ← Complex.exp_natCast_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- For a symmetric translation invariant matrix, the Bloch matrix at `-k` is the transpose of the
Bloch matrix at `k`, for every complex `k`. -/
theorem blochMatrix_neg [NeZero L]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    (ht : t.IsSymm) (hinv : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q'))
    (k : Fin D → ℂ) : blochMatrix t (-k) = (blochMatrix t k)ᵀ := by
  ext q q'
  have hn (z : Fin D → ZMod L) : momentumPairing (-k) z = -momentumPairing k z := by
    simp [momentumPairing, Finset.sum_neg_distrib]
  simp only [blochMatrix, Matrix.of_apply, transpose_apply]
  rw [← Equiv.sum_comp (Equiv.neg (Fin D → ZMod L))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h := hinv z (-z) q 0 q'
  rw [neg_add_cancel, zero_add] at h
  rw [Equiv.neg_apply, ← h, ht.apply]
  simp [blochPhase, hn, add_comm]

variable [Fintype Q] [DecidableEq Q]

private theorem exists_bound_det (Q : Type*) [Fintype Q] [DecidableEq Q] (C : ℝ) :
    ∃ B, ∀ A : Matrix Q Q ℂ, (∀ i j, ‖A i j‖ ≤ C) → ‖A.det‖ ≤ B := by
  have hc : Continuous fun A : Q → Q → ℂ ↦ (Matrix.of A).det :=
    Continuous.matrix_det continuous_id
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Q → Q → ℂ) |C|).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, fun A hA ↦ hB (fun i j ↦ A i j) (mem_closedBall_zero_iff.mpr ?_)⟩
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ (hA i j).trans (le_abs_self _)

private theorem det_scalar_sub {A : Matrix Q Q ℂ} (ha : A.IsHermitian) (z : ℂ) :
    (Matrix.scalar Q z - A).det = ∏ j, (z - ha.eigenvalues₀ j) := by
  rw [← Matrix.eval_charpoly, ha.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  symm
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _
    (fun i ↦ by simp [IsHermitian.eigenvalues])

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)]
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {u : I → Fin D → ℝ} {v : Fin D → ℝ} {e : I → ℝ} {b C ρ : ℝ}

private theorem exists_bound_bloch_line (hρ : 0 < ρ)
    (hb : ∀ i k, k ∈ momentumStrip ρ → ∀ q q',
      ‖(blochMatrix (t i) k - (e i : ℂ) • 1 - (b : ℂ) • 1) q q'‖ ≤ C)
    (hu : Tendsto u l (𝓝 v)) {a : I → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) :
    ∃ R > 0, ∃ B, ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) R,
      ‖((a i : ℂ) • 1 - (blochMatrix (t i) (fun μ ↦ z * u i μ) -
        (e i : ℂ) • 1)).det‖ ≤ B := by
  let f (z : ℂ × (Fin D → ℝ)) := fun μ ↦ z.1 * (z.2 μ : ℂ)
  have hc : Continuous f := by unfold f; fun_prop
  have hf : f (0, v) ∈ momentumStrip ρ := by simp [momentumStrip, f, hρ]
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1
    ((hc.tendsto (0, v)) ((isOpen_momentumStrip ρ).mem_nhds hf))
  obtain ⟨R, hR, hR'⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨B, hB⟩ := exists_bound_det Q (|a₀ - b| + 1 + C)
  refine ⟨R, hR, B, ?_⟩
  have ht := (ha.sub_const b).abs
  filter_upwards [hu.eventually hV, ht.eventually (gt_mem_nhds (lt_add_one _))]
    with i hi hi'
  intro z hz
  have hs : f (z, u i) ∈ momentumStrip ρ := h (show (z, u i) ∈ U ×ˢ V from ⟨hR' hz, hi⟩)
  apply hB
  intro q q'
  have he (A : Matrix Q Q ℂ) :
      (a i : ℂ) • 1 - A = ((a i - b : ℝ) : ℂ) • 1 - (A - (b : ℂ) • 1) := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [he, Matrix.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hb i _ hs q q'))
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs
  · simpa only [mul_one, Complex.norm_real, Real.norm_eq_abs] using le_of_lt hi'
  · simp only [mul_zero, norm_zero]
    positivity

/-- **The quadratic rise of a simple level on growing tori.** Let the Bloch matrices of symmetric
hopping matrices be uniformly bounded in a strip after subtraction of scalars, and let their ordered
eigenvalues converge at torus momenta to continuous levels `F`, of which `F · j` is simple at zero.
If `F (s v) j = F 0 j + a s² + o(s²)` as `s → 0⁺`, then `(G i (r i • u i) j - G i 0 j) / r i² → a`
for every `r i → 0⁺` and `u i → v` such that `r i • u i` are torus momenta. -/
theorem tendsto_blochLevel_div_sq
    (ht : ∀ i, (t i).IsSymm)
    (hinv : ∀ i v x q y q', t i (x + v, q) (y + v, q') = t i (x, q) (y, q'))
    (hρ : 0 < ρ)
    (hb : ∀ i k, k ∈ momentumStrip ρ → ∀ q q',
      ‖(blochMatrix (t i) k - (e i : ℂ) • 1 - (b : ℂ) • 1) q q'‖ ≤ C)
    {G : I → (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hG : ∀ i k, ∃ h : (blochMatrix (t i) (fun μ ↦ k μ) - (e i : ℂ) • 1).IsHermitian,
      G i k = h.eigenvalues₀)
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hs : ∀ k (p : I → Fin D → ℝ), (∀ i, IsTorusMomentum (P i) (fun μ ↦ p i μ)) →
      Tendsto p l (𝓝 k) → ∀ j, Tendsto (fun i ↦ G i (p i) j) l (𝓝 (F k j)))
    (hc : ContinuousAt F 0) {j : Fin (Fintype.card Q)}
    (hj : ∀ k, F 0 k = F 0 j → k = j)
    {r : I → ℝ} (hr : Tendsto r l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 v))
    (hk : ∀ i, IsTorusMomentum (P i) (fun μ ↦ ((r i • u i) μ : ℂ)))
    {a : ℝ} (ha : Tendsto (fun s : ℝ ↦ (F (s • v) j - F 0 j) / s ^ 2)
      (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun i ↦ (G i (r i • u i) j - G i 0 j) / r i ^ 2) l (𝓝 a) := by
  have hz : Tendsto (fun i ↦ G i 0 j) l (𝓝 (F 0 j)) :=
    hs 0 (fun _ ↦ 0) (fun i ↦ by
      simp only [Pi.zero_apply, Complex.ofReal_zero]
      exact isTorusMomentum_zero _)
      tendsto_const_nhds j
  obtain ⟨R, hR, B, hB⟩ := exists_bound_bloch_line hρ hb hu hz
  let A (i : I) (z : ℂ) := (G i 0 j : ℂ) • 1 -
    (blochMatrix (t i) (fun μ ↦ z * u i μ) - (e i : ℂ) • 1)
  have hd (i) : DifferentiableOn ℂ (fun z ↦ (A i z).det) (ball 0 R) := by
    refine differentiableOn_det (A := A i) fun x y ↦ ?_
    simp only [A, Matrix.sub_apply]
    have hm : Differentiable ℂ (fun z : ℂ ↦ fun μ ↦ z * u i μ) := by fun_prop
    refine Differentiable.differentiableOn (.sub (by fun_prop) (.sub ?_ (by fun_prop)))
    exact (differentiable_blochMatrix (t i) x y).comp hm
  have he (i) (z : ℂ) : (A i (-z)).det = (A i z).det := by
    have H : A i (-z) = (A i z)ᵀ := by
      have hneg : (fun μ ↦ -z * u i μ) = -(fun μ ↦ z * u i μ) := by ext; simp
      simp only [A, hneg, blochMatrix_neg (ht i) (hinv i), transpose_sub, transpose_smul,
        transpose_one]
    rw [H, det_transpose]
  have hf (i) (s : ℝ) :
      (A i s).det = ∏ k, ((G i 0 j : ℂ) - G i (s • u i) k) := by
    obtain ⟨h, hh⟩ := hG i (s • u i)
    rw [hh, ← det_scalar_sub h]
    simp only [A, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
  have hh (s : ℝ) (_ : 0 ≤ s) (n : I → ℕ) (hn : Tendsto (fun i ↦ n i * r i) l (𝓝 s)) :
      ∀ k, Tendsto (fun i ↦ G i ((n i * r i) • u i) k) l (𝓝 (F (s • v) k)) := by
    refine hs _ _ (fun i ↦ ?_) (hn.smul hu)
    rw [mul_smul]
    exact (hk i).nat_mul (n i)
  have hc' : ContinuousAt (fun s : ℝ ↦ F (s • v)) 0 := by
    have h : ContinuousAt (fun s : ℝ ↦ s • v) 0 := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ ↦ s • v) (g := F) (by simpa using hc) h
  simpa only [zero_smul] using tendsto_level_div_sq_of_samples
    (G := fun i s ↦ G i (s • u i)) (F := fun s ↦ F (s • v)) j hR hr hd hB he
    (by simpa only [zero_smul] using hf) hh hc' (by simpa only [zero_smul] using hj)
    (by simpa only [zero_smul] using ha)

end LGT
