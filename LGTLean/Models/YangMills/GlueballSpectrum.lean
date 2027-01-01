/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballInfiniteMatrix
import LGTLean.Models.YangMills.GaugeInvariantLoops
import LGTLean.Net.ApproximateEigenvector
import LGTLean.Reduction.RestrictedSpectrum
import LGTLean.Reduction.WavePacketFrame

/-!
# The glueballs in the spectrum of the infinite system

Let `M(k)` be the matrix of the Hamiltonian of one glueball at the momentum `k` in infinite volume
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`). For every real momentum `k` the eigenvalues of
`M(k)` are in the spectrum of the Hamiltonian of the infinite lattice `ℤ^D`, the generator of the
dynamics in the Hilbert space of the vacuum
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.mem_spectrumSet`), and in the spectrum of its
restriction to the gauge-invariant sector
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.mem_spectrumSet_gaugeInvariantFlow`).

*Proof.* Let `v` be a unit eigenvector of `M(k₀)` with the eigenvalue `z`, and let `g_{(x, q)}` be
the projection on the band of the state `tr U_p Ψ_0` of a large torus. The wave packet
`w = ∑_x e^{i k₀ · x} ∑_q v_q g_{(x, q)}` over the box with `N^D` points has a norm of at least
`N^{D/2} / 3`, and `‖(H - E_0 - z) w‖² ≤ B (ε N^D + 2 D C N^{D - 1})` with constants `B` and
`C = C(ε)` that do not depend on the torus, because `M` is continuous
(`LGT.norm_packet_frame_sq_le`). For large `N` this is an approximate eigenvector. The box is fixed
while the period of the torus tends to infinity, so the wave packets converge to a vector of the
Hilbert space of the infinite system (`LGT.YangMills.exists_mem_graph_of_projections`). It is gauge
invariant, because `tr U_p` is. Approximate eigenvectors belong to a point of the spectrum
(`ManyBody.mem_spectrumSet_of_approx`).
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

private theorem packet_arithmetic {κ ε N u w : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 6)
    (hκ2 : κ ≤ ε / 12) (hN : 0 ≤ N) (hu : N / 3 - κ * N ≤ u) (hw : w ≤ κ * N + κ * N) :
    N / 6 ≤ u ∧ w ≤ ε * u := by
  have h1 : N / 6 ≤ u := by linarith [mul_le_mul_of_nonneg_right hκ1 hN]
  refine ⟨h1, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (show N ≤ 6 * u by linarith) hκ
  have h3 := mul_le_mul_of_nonneg_right hκ2 (show 0 ≤ u by linarith)
  linarith

/-- The character of a torus has a real momentum. -/
theorem exists_real_momentum {D L : ℕ} [NeZero L] (χ : AddChar (Fin D → ZMod L) ℂ) :
    ∃ k : Fin D → ℝ, ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ) := by
  refine ⟨fun μ ↦ (χ (Pi.single μ 1)).arg, fun μ ↦ ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single μ 1))
  rw [AddChar.norm_apply, Complex.ofReal_one, one_mul, mul_comm] at h1
  exact h1.symm

section Matrix

variable {Q : Type*} [Fintype Q]

/-- **The square norm of `(M(k) - z) v`** near a momentum with the eigenvector `v`. -/
theorem exists_norm_mulVec_sub_sq_le {D : ℕ} {M : (Fin D → ℝ) → Matrix Q Q ℂ} (hM : Continuous M)
    (hper : ∀ k (n : Fin D → ℤ), M (fun μ ↦ k μ + 2 * Real.pi * n μ) = M k) {R : ℝ}
    (hR : ∀ k q q', ‖M k q q'‖ ≤ R) {k₀ : Fin D → ℝ} {z : ℂ} {v : Q → ℂ}
    (hv : M k₀ *ᵥ v = z • v) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ k,
      ∑ q, ‖(M k *ᵥ v) q - z * v q‖ ^ 2 ≤ ε + C * ∑ μ,
        ‖Complex.exp (Complex.I * k μ) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2 := by
  let G : (Fin D → ℝ) → ℝ := fun k ↦ ∑ q, ‖(M k *ᵥ v) q - z * v q‖ ^ 2
  have hG0 : ∀ k, 0 ≤ G k := fun k ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have hG : Continuous G := by
    refine continuous_finsetSum _ fun q _ ↦ ((Continuous.sub ?_ continuous_const).norm.pow 2)
    exact (continuous_apply q).comp (hM.matrix_mulVec continuous_const)
  have hk₀ : G k₀ = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hv, Pi.smul_apply, smul_eq_mul, sub_self, norm_zero, zero_pow two_ne_zero]
  let F : (Fin D → ℝ) → ℂ := fun k ↦ (Real.sqrt (G k) : ℂ)
  have hR0 : ∀ k q, ‖(M k *ᵥ v) q - z * v q‖ ≤ Fintype.card Q * |R| * ‖v‖ + ‖z‖ * ‖v‖ :=
    fun k q ↦ by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ q).trans
        (norm_mulVec_le_of_entries (abs_nonneg R) (fun q q' ↦ (hR k q q').trans (le_abs_self R))
          v)) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg z)
  obtain ⟨C, hC, h⟩ := exists_norm_sub_sq_le (F := F) (k₀ := k₀)
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hG)).continuousAt
    (fun k n ↦ by simp only [F, G, hper])
    (M := Real.sqrt (∑ _q : Q, (Fintype.card Q * |R| * ‖v‖ + ‖z‖ * ‖v‖) ^ 2)) (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hR0 k q) 2)) hε
  refine ⟨C, hC, fun k ↦ (le_of_eq ?_).trans (h k)⟩
  have h1 : F k₀ = 0 := by
    simp only [F, hk₀, Real.sqrt_zero, Complex.ofReal_zero]
  rw [h1, sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hG0 k)]

/-- The square norm of `(N - z) v` for a matrix `N` close to `M`. -/
theorem sum_norm_mulVec_sub_sq_le {M N : Matrix Q Q ℂ} {δ ε S : ℝ} (hδ : 0 ≤ δ)
    (hN : ∀ q q', ‖(N - M) q q'‖ ≤ δ) {v : Q → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 = 1)
    (hδε : (Fintype.card Q : ℝ) * (Fintype.card Q * δ) ^ 2 ≤ ε / 4) {z : ℂ}
    (hM : ∑ q, ‖(M *ᵥ v) q - z * v q‖ ^ 2 ≤ ε / 4 + S) :
    ∑ q, ‖(N *ᵥ v) q - z * v q‖ ^ 2 ≤ ε + 2 * S := by
  have h1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q ↦ by
    have h2 := Finset.single_le_sum (f := fun q ↦ ‖v q‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ q)
    rw [hv] at h2
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2
  have h2 : ∀ q, ‖((N - M) *ᵥ v) q‖ ≤ Fintype.card Q * δ := fun q ↦
    (norm_le_pi_norm _ q).trans ((norm_mulVec_le_of_entries hδ hN v).trans
      (mul_le_of_le_one_right (by positivity) h1))
  have h3 : ∀ q, ‖(N *ᵥ v) q - z * v q‖ ^ 2 ≤
      2 * (Fintype.card Q * δ) ^ 2 + 2 * ‖(M *ᵥ v) q - z * v q‖ ^ 2 := fun q ↦ by
    have h4 : (N *ᵥ v) q - z * v q = ((N - M) *ᵥ v) q + ((M *ᵥ v) q - z * v q) := by
      rw [sub_mulVec, Pi.sub_apply]
      ring
    rw [h4]
    have h5 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (((N - M) *ᵥ v) q) ((M *ᵥ v) q - z * v q)) 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (h2 q) 2
    nlinarith [sq_nonneg (‖((N - M) *ᵥ v) q‖ - ‖(M *ᵥ v) q - z * v q‖)]
  refine (Finset.sum_le_sum fun q _ ↦ h3 q).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  linarith

end Matrix

section Band

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ} {ζ : ℂ}
  {g' y : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

/-- The vectors `y` have an invariant expansion. -/
theorem IsLinkBasis.IsCovariantBand.exists_expansion_energy
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hc : hb.IsCreatedFrame dir ori β a θ K Ψ E Φ ζ g' y) :
    ∃ f : (Fin D → ZMod L) → Matrix (Q) (Q) ℂ, ∀ x q',
      y (x, q') = ∑ z, ∑ q, f z q q' • Φ (z + x, q) := by
  obtain ⟨f, hf⟩ := h.exists_expansion hc.mem_span hc.inner_sub_eq_zero
  exact LGT.exists_expansion_energy (X := (Fin D → ZMod L) × Fin D → κ)
    (Φ := Φ) (y := y) (g := g') (c := f) (t := t) (d := fun x ↦ ∑ e, a * ev (x e))
    (T := ∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
    h.basis_eigen h.shift_matrix hf
    (e := ((E 0 + 4 * a * c : ℝ) : ℂ)) hc.energy

/-- **The norms of a wave packet and of its image** under `H - E_0 - 4 a c - z`, as sums with a
fixed number of terms, on a torus whose matrices are close to the limit. -/
theorem IsLinkBasis.IsCovariantBand.packet_bounds (hL : 5 ≤ L)
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hc : hb.IsCreatedFrame dir ori β a θ K Ψ E Φ ζ g' y) (hη : 0 ≤ K * (θ / a))
    (hN : Fintype.card (Q) * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    {v : Q → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 = 1) {z : ℂ} {k₀ : Fin D → ℝ} {ε C : ℝ}
    (hC : 0 ≤ C)
    (he : ∀ χ : AddChar (Fin D → ZMod L) ℂ, ∃ N : Matrix (Q) (Q) ℂ,
      (∀ q', ∑ x, χ x • y (x, q') = ∑ q, N q q' • ∑ x, χ x • g' (x, q)) ∧
      ∑ q, ‖(N *ᵥ v) q - z * v q‖ ^ 2 ≤ ε + C * ∑ μ,
        ‖χ (Pi.single μ 1) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2) {N : ℕ} (hNL : N < L) {κ' : ℝ}
    (hκ : 0 ≤ κ')
    (hNκ : ((Fintype.card n : ℝ) ^ 2 + 1 + K * (θ / a)) *
      (ε * N ^ D + C * (D * (2 * N ^ (D - 1)))) ≤ κ' ^ 2 * N ^ D) :
    Real.sqrt (N ^ D) / 3 ≤ ‖∑ j : (Fin D → Fin N) × Q,
        ((∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (j.1 μ).val) * v j.2) •
          g' (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2)‖ ∧
      ‖∑ j : (Fin D → Fin N) × Q,
        ((∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (j.1 μ).val) * v j.2) •
          (y (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2) - z •
            g' (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2))‖ ≤ κ' * Real.sqrt (N ^ D) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hω : ∀ μ, ‖Complex.exp (Complex.I * k₀ μ)‖ = 1 := fun μ ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hbd := norm_sum_projections_sq_mem (g' := g') hη hc.half_le_norm
    (IsLinkBasis.norm_projection_le (hb := hb) (h.orthonormal.norm_eq_one 0) hc.mem_span
      hc.inner_sub_eq_zero) hN hc.norm_inner_sub_le
  have hpt : ∀ x : Fin D → Fin N, (fun μ ↦ ((x μ).val : ZMod L)) + torusPoint L 0 =
      torusPoint L fun μ ↦ ((x μ).val : ℤ) := fun x ↦ by
    funext μ
    simp [torusPoint, sub_eq_add_neg]
  set φ := boxPacket (P := L) N fun μ ↦ Complex.exp (Complex.I * k₀ μ) with hφ
  have hsum : ∀ f : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
      ∑ j : (Fin D → Fin N) × Q,
        ((∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (j.1 μ).val) * v j.2) •
          f (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2) =
        ∑ x, φ x • ∑ q, v q • f (x + torusPoint L 0, q) := fun f ↦ by
    rw [hφ, sum_boxPacket_smul hNL.le fun x ↦ ∑ q, v q • f (x + torusPoint L 0, q),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hpt, smul_smul]
  have hR : (0 : ℝ) ≤ N ^ D := by positivity
  constructor
  · rw [hsum g']
    have h2 := (hbd fun p ↦ φ (p.1 - torusPoint L 0) * v p.2).1
    have h3 : ∑ p : (Fin D → ZMod L) × Q, (φ (p.1 - torusPoint L 0) * v p.2) • g' p =
        ∑ x, φ x • ∑ q, v q • g' (x + torusPoint L 0, q) := by
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.addRight (torusPoint L 0))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Equiv.coe_addRight, add_sub_cancel_right, smul_smul]
    have h4 : ∑ p : (Fin D → ZMod L) × Q, ‖φ (p.1 - torusPoint L 0) * v p.2‖ ^ 2 =
        (N : ℝ) ^ D := by
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.addRight (torusPoint L 0)),
        ← sum_norm_boxPacket_sq (P := L) hNL.le hω]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [norm_mul, mul_pow]
      rw [← Finset.mul_sum, hv, mul_one, Equiv.coe_addRight, add_sub_cancel_right]
    rw [h3, h4] at h2
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 (le_trans ?_ h2)
    rw [div_pow, Real.sq_sqrt hR]
    linarith
  · rw [hsum fun p ↦ y p - z • g' p]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hR]
    obtain ⟨f, hf⟩ := h.exists_expansion hc.mem_span hc.inner_sub_eq_zero
    obtain ⟨f', hf'⟩ := h.exists_expansion_energy hc
    exact (norm_packet_frame_sq_le h.basis_orthonormal hf hf' (by positivity)
      (fun χ u ↦ (norm_planeWave_sq_mem hbd χ u).2) (torusPoint L 0) v hC he hNL).trans hNκ

end Band

section Limit

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b
    (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g ρ : ℝ}

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The matrix `M(k)` on an eigenvector of `M(k₀)`. -/
private theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_near {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (ha : 0 < a) (hc₀ : 0 < c)
    {k₀ : Fin D → ℝ} {z : ℂ}
    {v : Q → ℂ} (hv' : (M fun μ ↦ k₀ μ) *ᵥ v = z • v) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ k : Fin D → ℝ, ∑ q, ‖((M fun μ ↦ k μ) *ᵥ v) q - z * v q‖ ^ 2 ≤ ε + C * ∑ μ,
      ‖Complex.exp (Complex.I * k μ) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2 :=
  exists_norm_mulVec_sub_sq_le (M := fun k : Fin D → ℝ ↦ M fun μ ↦ k μ) hM.continuous
    (fun k n ↦ by
      rw [← hM.periodic (fun μ ↦ (k μ : ℂ)) n]
      congr 1
      funext μ
      push_cast
      ring) (R := K' * θ + 4 * a * c) (fun k q q' ↦ by
      have h1 := hM.norm_sub_le _ (ofReal_mem_momentumStrip k) q q'
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at h1
      have h2 : ‖((4 * a * c : ℝ) : ℂ) • (if q = q' then 1 else 0 : ℂ)‖ ≤ 4 * a * c := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        split_ifs
        · rw [norm_one, mul_one]
        · rw [norm_zero, mul_zero]
          positivity
      have h3 := norm_le_norm_add_norm_sub' (M (fun μ ↦ (k μ : ℂ)) q q')
        (((4 * a * c : ℝ) : ℂ) • (if q = q' then 1 else 0 : ℂ))
      linarith) hv' hε

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The matrices of all large tori on an eigenvector of `M(k₀)`. -/
private theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_near_frame {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (ha : 0 < a) (hc₀ : 0 < c)
    {k₀ : Fin D → ℝ} {z : ℝ}
    {v : Q → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 = 1)
    (hv' : (M fun μ ↦ k₀ μ) *ᵥ v = (z : ℂ) • v) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ C, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
      {ζ : ℂ} {g' y : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)},
      5 ≤ L → L₀ ≤ L → hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam →
      hb.IsCreatedFrame dir ori β a θ K Ψ E Φ ζ g' y →
      ∀ χ : AddChar (Fin D → ZMod L) ℂ, ∃ N : Matrix (Q) (Q) ℂ,
        (∀ q', ∑ x, χ x • y (x, q') = ∑ q, N q q' • ∑ x, χ x • g' (x, q)) ∧
        ∑ q, ‖(N *ᵥ v) q - ((z - 4 * a * c : ℝ) : ℂ) * v q‖ ^ 2 ≤ ε₂ + C * ∑ μ,
          ‖χ (Pi.single μ 1) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hF₁⟩ := hM.exists_near ha hc₀ hv' (ε := ε₂ / 4) (by positivity)
  set n : ℝ := (Fintype.card (Q) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set δ : ℝ := min 1 (ε₂ / (4 * (n ^ 3 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : n * (n * δ) ^ 2 ≤ ε₂ / 4 := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ ε₂ / (4 * (n ^ 3 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ n ^ 3 := by positivity
    have h4 : n ^ 3 * δ ^ 2 ≤ n ^ 3 * δ := mul_le_mul_of_nonneg_left (by nlinarith) h3
    nlinarith
  obtain ⟨L₀, hL₀⟩ := hM.frame δ hδ0
  refine ⟨2 * C₁, by positivity, L₀, fun {L} _ {m Ψ E Φ t lam ζ g' y} hL hL' h hc χ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_real_momentum χ
  obtain ⟨A, -, h1, h2⟩ := hL₀ hL hL' h hc _ (ofReal_mem_momentumStrip k) χ hk
  generalize A⁻¹ * (blochMatrix t (fun μ ↦ (k μ : ℂ)) - ((E 0 + 4 * a * c : ℝ) : ℂ) • 1) * A = N₁
    at h1 h2
  refine ⟨N₁, h1, ?_⟩
  simp only [hk]
  rw [mul_assoc 2 C₁]
  refine sum_norm_mulVec_sub_sq_le hδ0.le h2 hv hδ2 ((le_of_eq ?_).trans (hF₁ k))
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

omit [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **Wave packets of a fixed size** on all large tori, for an eigenvector of `M(k₀)`. -/
private theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_packet {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (ha : 0 < a) (hc₀ : 0 < c)
    (hη : 0 ≤ K * (θ / a))
    (hN : Fintype.card (Q) * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    {k₀ : Fin D → ℝ} {z : ℝ} {v : Q → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 = 1)
    (hv' : (M fun μ ↦ k₀ μ) *ᵥ v = (z : ℂ) • v) {κ : ℝ} (hκ0 : 0 < κ) :
    ∃ N : ℕ, 0 < N ∧ ∃ L₀ : ℕ, ∀ {L : ℕ} [NeZero L] {m : ℕ}
      {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {E : Fin (m + 1) → ℝ}
      {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
      {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
      {ζ : ℂ} {g' y : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)},
      5 ≤ L → L₀ ≤ L → hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam →
      hb.IsCreatedFrame dir ori β a θ K Ψ E Φ ζ g' y →
      Real.sqrt (N ^ D) / 3 ≤ ‖∑ j : (Fin D → Fin N) × Q,
          ((∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (j.1 μ).val) * v j.2) •
            g' (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2)‖ ∧
        ‖∑ j : (Fin D → Fin N) × Q,
          ((∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (j.1 μ).val) * v j.2) •
            (y (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2) - ((z - 4 * a * c : ℝ) : ℂ) •
              g' (torusPoint L fun μ ↦ ((j.1 μ).val : ℤ), j.2))‖ ≤ κ * Real.sqrt (N ^ D) := by
  have hB0 : 0 < (Fintype.card n : ℝ) ^ 2 + 1 + K * (θ / a) := by positivity
  obtain ⟨ε₂, hε₂, hpk⟩ := exists_packet_constants D hκ0 hB0
  obtain ⟨C₁, hC₁, L₀, hL₀⟩ := hM.exists_near_frame ha hc₀ hv hv' hε₂
  obtain ⟨N, hN0, hNκ⟩ := hpk C₁ hC₁
  exact ⟨N, hN0, N + 1 + L₀, fun hL hL' h hc ↦ h.packet_bounds hL hc hη hN hv hC₁
    (hL₀ hL (by omega) h hc) (by omega) hκ0.le hNκ⟩

/-- **Approximate eigenvectors of the infinite system** for a real eigenvalue `z` of `M(k₀)` at a
real momentum `k₀`. They belong to every closed subspace `V` of the Hilbert space of the vacuum `Ω`
that is invariant under the dynamics and contains the vectors `tr U_p Ω`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_approximate_eigenvector {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (hR : IsIrrepBasis R b)
    (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card (Q) * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) {k₀ : Fin D → ℝ} {z : ℝ}
    (hz : (z : ℂ) ∈ spectrum ℂ (M fun μ ↦ k₀ μ))
    {V : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS} [CompleteSpace V]
    (hV : (hb.vacuumFlow hs).Preserves V)
    (hVl : ∀ x q, hb.localVacuumVector hs (hb.localPlaquette x (dir q) (ori q)) ∈ V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u w, (u, w) ∈ (hb.vacuumFlow hs).generator.graph ∧ u ∈ V ∧ u ≠ 0 ∧
      ‖w - (z : ℂ) • u‖ ≤ ε * ‖u‖ := by
  classical
  have ha := hs.electric_pos
  have hη : 0 ≤ K * (θ / a) := by positivity
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  choose ζ g' y hc using fun i ↦ (h i).exists_isCreatedFrame
  have hP : Tendsto (fun i : ℕ ↦ i + 5) atTop atTop := tendsto_add_atTop_nat 5
  obtain ⟨v, hv, hv'⟩ := exists_unit_eigenvector hz
  set κ : ℝ := min (1 / 6) (ε / 12) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN0, L₀, hL₀⟩ := hM.exists_packet ha hs.gap_pos hη hN hv hv' hκ0
  have hR0 : 0 < Real.sqrt ((N : ℝ) ^ D) :=
    Real.sqrt_pos.2 (pow_pos (Nat.cast_pos.2 hN0) D)
  have key := fun (i : ℕ) (hi : L₀ ≤ i) ↦ hL₀ (by omega) (by omega) (h i) (hc i)
  obtain ⟨u, w, huw, huM, hu, hw⟩ := exists_mem_graph_of_projections hR hT hP
    (fun i ↦ by omega) h hs hg hK hθ hsm hsm' (fun i ↦ (hc i).mem_span)
    (fun i ↦ (hc i).energy_mem_span) (fun i ↦ (hc i).inner_sub_eq_zero) (fun i ↦ (hc i).energy)
    hV hVl (J := (Fin D → Fin N) × Q) (fun j μ ↦ ((j.1 μ).val : ℤ)) (fun j ↦ j.2)
    (fun j ↦ (∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (j.1 μ).val) * v j.2) z
    (A := Real.sqrt (N ^ D) / 3) (B := κ * Real.sqrt (N ^ D)) (ε := κ * Real.sqrt (N ^ D))
    ((eventually_ge_atTop L₀).mono fun i hi ↦ (key i hi).1)
    ((eventually_ge_atTop L₀).mono fun i hi ↦ (key i hi).2) (by positivity)
  obtain ⟨h1, h2⟩ := packet_arithmetic hκ0.le (min_le_left _ _) (min_le_right _ _) hR0.le hu hw
  refine ⟨u, w + (z : ℂ) • u, UnitaryFlow.mem_generator_graph_of_rotate z huw, huM, fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero] at h1
    linarith
  · rw [add_sub_cancel_right]
    exact h2

/-- **The eigenvalues of `M(k)` belong to the spectrum of the infinite system**: for every real
momentum `k` they are in the spectrum of the generator of the dynamics in the Hilbert space of the
vacuum of the infinite lattice. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.mem_spectrumSet {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (hR : IsIrrepBasis R b)
    (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card (Q) * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) {k₀ : Fin D → ℝ} {z : ℝ}
    (hz : (z : ℂ) ∈ spectrum ℂ (M fun μ ↦ k₀ μ)) :
    (z : ℂ) ∈ spectrumSet (hb.vacuumFlow hs).generator := by
  have hc : CompleteSpace (⊤ : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS) :=
    isClosed_univ.completeSpace_coe
  refine mem_spectrumSet_of_approx (hb.vacuumFlow hs).isSelfAdjoint_generator.isClosed
    fun ε hε ↦ ?_
  obtain ⟨u, w, h1, -, h2, h3⟩ := hM.exists_approximate_eigenvector hR hT hs hg hK hθ hsm hsm' hN
    hband hz (V := ⊤) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial) hε
  exact ⟨u, w, h1, h2, h3⟩

/-- **The glueballs are excitations in the gauge-invariant sector of the infinite system**: for
every real momentum `k` the eigenvalues of `M(k)` are in the spectrum of the Hamiltonian restricted
to the closed span of the vectors `X Ω` with gauge-invariant quasi-local operators `X`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.mem_spectrumSet_gaugeInvariantFlow {K' : ℝ}
    {M : (Fin D → ℂ) → Matrix (Q) (Q) ℂ}
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) (hR : IsIrrepBasis R b)
    (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a c g)
    (hN : Fintype.card (Q) * (K * (θ / a) * distanceSum D (1 / 8)) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) {k₀ : Fin D → ℝ} {z : ℝ}
    (hz : (z : ℂ) ∈ spectrum ℂ (M fun μ ↦ k₀ μ)) :
    (z : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator := by
  have hV := hb.preserves_gaugeInvariantSector hT hs
  exact mem_spectrumSet_restrict_of_approx hV fun ε hε ↦ hM.exists_approximate_eigenvector hR hT hs
    hg hK hθ hsm hsm' hN hband hz hV (fun x q ↦ hb.plaquette_mem_gaugeInvariantSector hs x
      (dir q).property _ (hb.localPlaquette_val x (dir q) (ori q))) hε

end Limit

end YangMills

end LGT

end
