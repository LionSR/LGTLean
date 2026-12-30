/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CodeDistance
import LGTLean.Examples.AbelianFlow.DepthScaling
import LGTLean.Examples.AbelianFlow.ThinRecovery
import LGTLean.Net.SpectralFlow.WindowBasis

/-!
# From a uniform spectral rectangle to a family of codes

The spectral hypothesis need only hold for positive first field. At first field zero the
same bounds follow by a finite-volume limit. The resulting rectangle is closed on all
four sides. Spectral flow then gives all exponents on the *same* subspace, with constants
independent of the couplings in the rectangle and the size of the torus.
-/

open Filter Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {a b J h a₀ h₀ δ g M : ℝ}

/-- The code and coherent recovery estimates for all positive filter indices. They use the
spectral threshold `g` and an upper bound `M` on the sum of coupling magnitudes. -/
structure HasUniformCodeBounds (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (g M : ℝ) : Prop where
  gap_pos : 0 < g
  coupling_nonneg : 0 ≤ M
  code : ∀ p : ℕ, 1 ≤ p → HasCodeBounds W (codePrefactor p (g / 4) M)
    (rate p (g / 4) 8 2 M / 2) (kernelExponent p)
  decoder : ∀ p : ℕ, 1 ≤ p → HasCutDecoder W (decoderCost (g / 4) M)
    (rate p (g / 4) 8 2 M) (kernelExponent p)

variable [CommGroup G]

/-- A spectral window for all link configurations, counting `|G|²` levels. -/
def HasFieldWindow (G : Type*) [Fintype G] [DecidableEq G] [CommGroup G]
    (L : ℕ) [NeZero L] (a b J h δ g : ℝ) : Prop :=
  HasLowWindow (twoFieldMatrix_hermitian G L a b J h) (Fintype.card G ^ 2) δ g

/-- **Uniformity up to the first-field axis.** No decrease of the gap or loss in the
splitting estimate is needed at the boundary. -/
theorem HasFieldWindow.close_left (ha₀ : 0 < a₀)
    (H : ∀ a ∈ Set.Ioc 0 a₀, HasFieldWindow G L a b J h δ g) :
    ∀ a ∈ Set.Icc 0 a₀, HasFieldWindow G L a b J h δ g := by
  intro a ha
  rcases ha.1.eq_or_lt with he | ha'
  · subst a
    have ht : Tendsto (fun u ↦ twoFieldMatrix G L u b J h) (𝓝[>] 0)
        (𝓝 (twoFieldMatrix G L 0 b J h)) := by
      refine Continuous.continuousWithinAt (f := fun u ↦ twoFieldMatrix G L u b J h) ?_
      unfold twoFieldMatrix
      fun_prop
    refine HasLowWindow.of_tendsto (fun u ↦ twoFieldMatrix_hermitian G L u b J h)
      (twoFieldMatrix_hermitian G L 0 b J h) ht (by positivity) ?_
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT ha₀] with u hu
    exact H u hu
  · exact H a ⟨ha', ha.2⟩

/-- A window at every point of the open segment plus a specified final family gives
the transport hypothesis, with no choice of compatible energy origins. -/
theorem rayGap_of_windows {e : ℝ}
    {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (hf : IsLowFamily (twoFieldMatrix G L a b J h) ψ e δ g)
    (hδ : 0 ≤ δ) (hsmall : 8 * δ ≤ g)
    (H : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasFieldWindow G L (t * a) b J (t * h) δ g) :
    HasRayGap (fun i ↦ WithLp.toLp 2 (ψ i)) a b J h (g / 4) := by
  have hw : 2 * δ ≤ g / 4 := by linarith
  have hg : 4 * (g / 4) ≤ g + δ := by linarith
  refine ⟨⟨_, hf.vacua (twoFieldMatrix_hermitian G L ..) hw hg⟩, fun t ht ↦ ?_⟩
  obtain ⟨e', ψ', hf'⟩ := HasLowWindow.exists_family (H t ht)
  exact ⟨_, _, hf'.vacua (twoFieldMatrix_hermitian G L ..) hw hg⟩

/-- **All exponents simultaneously.** The states are given in advance. -/
theorem HasRayGap.uniformCodeBounds [Nontrivial G]
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (H : HasRayGap w a b J h (g / 4)) (hg : 0 < g) (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasUniformCodeBounds (Submodule.span ℂ (Set.range w)) g M :=
  ⟨hg, le_trans (by positivity) hM, fun _ hp ↦ H.codeBounds hp (by positivity) hM,
    fun _ hp ↦ H.cutDecoder hp (by positivity) hM⟩

/-- In addition to uniform error estimates, retain the gapped path that constructs
the code. This supplies an encoder on the *same* band, at any desired precision. -/
structure HasDressedCode (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (a b J h g M : ℝ) : Prop extends HasUniformCodeBounds W g M where
  strength : |a| + |b| + |J| + |h| ≤ M
  path : ∃ w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G),
    HasRayGap w a b J h (g / 4) ∧ W = Submodule.span ℂ (Set.range w)

theorem HasRayGap.dressedCode [Nontrivial G]
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (H : HasRayGap w a b J h (g / 4)) (hg : 0 < g) (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasDressedCode (Submodule.span ℂ (Set.range w)) a b J h g M :=
  ⟨H.uniformCodeBounds hg hM, hM, w, H, rfl⟩

/-- A free choice of orthonormal eigenfunctions at the specified point in the closed
rectangle. The same low family works for all estimates. -/
theorem dressedCode_of_rectangle [Nontrivial G] {e : ℝ}
    {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (hf : IsLowFamily (twoFieldMatrix G L a b J h) ψ e δ g)
    (hδ : 0 ≤ δ) (hsmall : 8 * δ ≤ g) (hg : 0 < g)
    (H : ∀ u ∈ Set.Icc 0 a₀, ∀ v ∈ Set.Icc 0 h₀, HasFieldWindow G L u b J v δ g)
    (ha : a ∈ Set.Icc 0 a₀) (hh : h ∈ Set.Icc 0 h₀) :
    HasDressedCode (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i)))
      a b J h g (a₀ + |b| + |J| + h₀) := by
  have h1 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasFieldWindow G L (t * a) b J (t * h) δ g :=
    H _ ⟨mul_nonneg ht.1.le ha.1, (mul_le_of_le_one_left ha.1 ht.2.le).trans ha.2⟩
      _ ⟨mul_nonneg ht.1.le hh.1, (mul_le_of_le_one_left hh.1 ht.2.le).trans hh.2⟩
  refine (rayGap_of_windows hf hδ hsmall h1).dressedCode hg ?_
  rw [abs_of_nonneg ha.1, abs_of_nonneg hh.1]
  linarith [ha.2, hh.2]

end LGT.AbelianFields

end
