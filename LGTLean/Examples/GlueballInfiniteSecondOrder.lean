/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSecondOrderMatrix
import LGTLean.Models.YangMills.GlueballInfiniteMatrix

/-!
# The glueballs of `SU(2)` at a momentum in infinite volume, to the second order

The matrix `M(k)` of one glueball at the momentum `k` in infinite volume
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`) has for real `k` the characteristic polynomial
of a Hermitian matrix, a limit of the matrices of the tori. For `SU(2)` the elements of this
Hermitian matrix differ from those of the explicit matrix `3 a + LGT.YangMills.secondOrderMatrix ((2
Re β)² / a) k` by a term of the third order
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_isHermitian_second`).
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Limit

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {D : ℕ} {β : ℂ} {a θ K g : ℝ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    (fun k ↦ C k.1) o c}

variable {K' : ℝ} {M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ}

/-- Along every sequence of bands of tori whose periods tend to infinity, and for momenta `k_i` of
the tori with the limit `k`, the Hermitian matrices `ε_i(k_i) - E_0` converge along an ultrafilter
to a matrix with the characteristic polynomial of `M(k)`, which is known to the second order. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_isHermitian_second
    (hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    {I : Type*}
    {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, PlaquetteIndex (P i) D →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix (PlaquetteIndex (P i) D) (PlaquetteIndex (P i) D) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsGlueballBand (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    {k : Fin D → ℝ} {k' : I → Fin D → ℝ} (hk' : ∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ))
    (hk'' : Tendsto k' l (𝓝 k)) :
    ∃ (U : Ultrafilter I) (N : Matrix (Directions D) (Directions D) ℂ), ↑U ≤ l ∧
      Tendsto (fun i ↦ blochMatrix (t i) (fun μ ↦ k' i μ) - (E i 0 : ℂ) • 1) U (𝓝 N) ∧
      N.IsHermitian ∧ N.charpoly = (M fun μ ↦ k μ).charpoly ∧ ∀ q q',
        ‖(N - (((3 * a : ℝ) : ℂ) • 1 + secondOrderMatrix ((2 * β.re) ^ 2 / a) fun μ ↦ k μ)) q q'‖ ≤
          K * distanceSum D (1 / 4) * (θ ^ 3 / a ^ 2) := by
  have hS : Continuous fun k : Fin D → ℝ ↦
      ((3 * a : ℝ) : ℂ) • 1 + secondOrderMatrix ((2 * β.re) ^ 2 / a) fun μ ↦ k μ := by
    have h6 : Continuous fun (k : Fin D → ℝ) (μ : Fin D) ↦ (k μ : ℂ) := by fun_prop
    exact continuous_const.add ((continuous_secondOrderMatrix _).comp h6)
  refine hM.exists_tendsto_isHermitian_of_approx hP h5 (fun i ↦ (h i).toIsCovariantBand) hk'
    hk'' hS fun i q q' ↦ ?_
  obtain ⟨χ, hχ⟩ := hk' i
  have h2 := (h i).norm_blochMatrix_sub_second_le ((by omega : 3 ≤ 5).trans (h5 i)) hK hθ hχ q q'
  refine (le_of_eq (congrArg norm ?_)).trans h2
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **At a real momentum `M(k)` has the characteristic polynomial of a Hermitian matrix**, and this
matrix is known to the second order. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_isHermitian_second
    (hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) :
    ∃ N : Matrix (Directions D) (Directions D) ℂ, N.IsHermitian ∧
      N.charpoly = (M fun μ ↦ k μ).charpoly ∧ ∀ q q',
        ‖(N - (((3 * a : ℝ) : ℂ) • 1 + secondOrderMatrix ((2 * β.re) ^ 2 / a) fun μ ↦ k μ)) q q'‖ ≤
          K * distanceSum D (1 / 4) * (θ ^ 3 / a ^ 2) := by
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  have hP := tendsto_add_atTop_nat 5
  obtain ⟨k', hk', hk''⟩ := exists_tendsto_isTorusMomentum hP k
  obtain ⟨-, N, -, -, h1, h2, h3⟩ := hM.exists_tendsto_isHermitian_second hK hθ hP
    (fun i ↦ by omega) h
    hk' hk''
  exact ⟨N, h1, h2, h3⟩

end Limit

end YangMills

end LGT

end
