/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballInfiniteMatrix
import LGTLean.Net.RayleighBounds
import LGTLean.Reduction.BlochSign

/-!
# Passing bounds on the energy above rest to infinite volume

Take a covariant band whose matrix at zero momentum has the constant vector as an
eigenvector. Suppose one can compare its energy with those at all other momenta
by inequalities on the quadratic form, uniform in the period. These estimates pass
to Hermitian matrices with the characteristic polynomials of the limiting Bloch matrices.
This distinction matters because the changes of basis in the definition of the limit
can fail to preserve the inner product.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- Bounds for a polarization with prescribed signs on the internal
states. The same change of sign is made on every torus and every
momentum. The vacuum subtraction and the limit commute with it. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_bounds_of_sign
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (s : Q → ℝ) (hs : ∀ i, s i * s i = 1)
    {f p : (Fin D → ℝ) → ℝ} {δ : ℝ} (hf : Continuous f) (hp : Continuous p)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ)
      (lam : (Fin D → ZMod L) → ℂ) (e : ℝ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
      signedMatrix s (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ)) (e + f k) (e + p k) δ) :
    ∃ r : ℝ, ∀ k : Fin D → ℝ, ∃ N : Matrix Q Q ℂ, N.IsHermitian ∧
      N.charpoly = (M fun μ ↦ k μ).charpoly ∧ HasRayleighBounds N (r + f k) (r + p k) δ := by
  classical
  choose m Ψ E Φ t lam e h he H using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP := tendsto_add_atTop_nat 5
  have h0 : ∀ i : ℕ, IsTorusMomentum (i + 5) fun μ ↦ (((0 : Fin D → ℝ) μ : ℝ) : ℂ) := fun i ↦
    ⟨1, fun μ ↦ by simp⟩
  let S := fun _ : Fin D → ℝ ↦ ((4 * a * c : ℝ) : ℂ) • (1 : Matrix Q Q ℂ)
  obtain ⟨U, N₀, hU, hN₀, -, -, -⟩ := hM.exists_tendsto_isHermitian_of_approx hP
    (fun i ↦ by omega) h (k := 0) (k' := fun _ ↦ 0) h0 tendsto_const_nhds
    (S := S) continuous_const (fun i ↦ (h i).norm_blochMatrix_sub_first_le (by omega) 0)
  let q : Q := Classical.arbitrary Q
  let r : ℝ := ((signedMatrix s N₀ *ᵥ fun _ ↦ 1) q).re
  have hr : Tendsto (fun i ↦ e i - E i 0) U (𝓝 r) := by
    have hc : Continuous fun B : Matrix Q Q ℂ ↦ ((B *ᵥ fun _ ↦ 1) q).re := by fun_prop
    have hu := ((continuous_signedMatrix s).tendsto N₀).comp hN₀
    refine ((hc.tendsto _).comp hu).congr fun i ↦ ?_
    have h2 : (fun μ ↦ (((0 : Fin D → ℝ) μ : ℝ) : ℂ)) = fun _ : Fin D ↦ (0 : ℂ) := by
      funext μ
      simp
    simp only [Function.comp_apply, signedMatrix_sub_smul hs, sub_mulVec, smul_mulVec, one_mulVec,
      h2, he i, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re]
  refine ⟨r, fun k ↦ ?_⟩
  obtain ⟨k', hk', hk''⟩ := exists_tendsto_isTorusMomentum (hP.mono_left hU) k
  obtain ⟨V, N, hV, hN, hNH, hNc, -⟩ := hM.exists_tendsto_isHermitian_of_approx
    (hP.mono_left hU) (fun i ↦ by omega) h hk' hk'' (S := S) continuous_const
    (fun i ↦ (h i).norm_blochMatrix_sub_first_le (by omega) (k' i))
  refine ⟨signedMatrix s N, isHermitian_signedMatrix s hNH, (charpoly_signedMatrix hs N).trans hNc,
    HasRayleighBounds.limit (fun i ↦ ?_) (((continuous_signedMatrix s).tendsto N).comp hN)
    ((hr.mono_left hV).add (((hf.tendsto k).comp hk'').mono_left hV))
    ((hr.mono_left hV).add (((hp.tendsto k).comp hk'').mono_left hV))⟩
  simp only [Function.comp_apply, signedMatrix_sub_smul hs, sub_add_eq_add_sub]
  exact (H i (k' i) (hk' i)).sub_smul (E i 0)

/-- **Bounds relative to the energy of the constant vector at rest.** Subtract the vacuum
energy before taking the limit. The functions `f` and `p` on the lower and upper sides can
be any continuous functions of real momentum. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_bounds
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {f p : (Fin D → ℝ) → ℝ} {δ : ℝ} (hf : Continuous f) (hp : Continuous p)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ)
      (lam : (Fin D → ZMod L) → ℂ) (e : ℝ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
      (blochMatrix t fun _ ↦ 0) *ᵥ (fun _ ↦ 1) = (e : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
        HasRayleighBounds (blochMatrix t fun μ ↦ k μ) (e + f k) (e + p k) δ) :
    ∃ r : ℝ, ∀ k : Fin D → ℝ, ∃ N : Matrix Q Q ℂ, N.IsHermitian ∧
      N.charpoly = (M fun μ ↦ k μ).charpoly ∧ HasRayleighBounds N (r + f k) (r + p k) δ := by
  apply hM.exists_rest_bounds_of_sign (fun _ ↦ 1) (fun _ ↦ one_mul _) hf hp
  simpa only [signedMatrix_const_one] using hband

/-- If the lower and upper comparisons agree at zero, their common value there is an
eigenvalue of the limiting matrix at rest. The two comparisons bound the least eigenvalue
at every real momentum. -/
theorem spectrum_of_rest_bounds {f p : (Fin D → ℝ) → ℝ} {r δ : ℝ} (hδ : 0 ≤ δ)
    (hf : f 0 = 0) (hp : p 0 = 0)
    (h : ∀ k : Fin D → ℝ, ∃ N : Matrix Q Q ℂ, N.IsHermitian ∧
      N.charpoly = (M fun μ ↦ k μ).charpoly ∧ HasRayleighBounds N (r + f k) (r + p k) δ) :
    (r : ℂ) ∈ spectrum ℂ (M fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ)) ∧ ∀ k : Fin D → ℝ,
      (∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), r + f k ≤ z.re) ∧
      ∃ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.re ≤ r + p k := by
  constructor
  · obtain ⟨N, hN, hc, hB⟩ := h 0
    rw [hf, hp, add_zero] at hB
    obtain ⟨z, hz, hz'⟩ := hB.exists_le hN
    have hr : r = z := le_antisymm (by simpa using hB.le_re hδ hz) hz'
    rwa [← spectrum_eq_of_charpoly_eq hc, hr]
  · intro k
    obtain ⟨N, hN, hc, hB⟩ := h k
    rw [← spectrum_eq_of_charpoly_eq hc]
    obtain ⟨z, hz, hz'⟩ := hB.exists_le hN
    exact ⟨fun _ h ↦ hB.le_re hδ h, z, hz, by simpa using hz'⟩

end LGT.YangMills
