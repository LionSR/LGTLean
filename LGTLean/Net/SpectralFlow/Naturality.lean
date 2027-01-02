/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Locality
import LGTLean.Net.SpectralFlow.Transport

/-!
# Spectral transport in a representation

A unital *-homomorphism carries the filtered generator and every step
of its walk to those for the represented Hamiltonian. This holds along
the same subsequence of subdivisions. A representation that preserves
the local regions also preserves the bound on interaction strength.

The application is to the inclusion `A ↦ A ⊗ 1` when extra systems may
participate in state preparation. The spectral hypothesis concerns the
original Hamiltonian, whose band dimension need not agree with the
multiplicity in the larger space.
-/

open Filter Matrix MeasureTheory NormedSpace SpectralFilter Topology LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private theorem continuous_rep (π : A →⋆ₐ[ℂ] B) : Continuous π :=
  (π.toAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le π x).continuous

private theorem rep_exp (π : A →⋆ₐ[ℂ] B) (x : A) : π (exp x) = exp (π x) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  exact map_exp π (continuous_rep π) x

private theorem map_real (π : A →⋆ₐ[ℂ] B) (t : ℝ) (x : A) :
    π (t • x) = t • π x :=
  (π.toAlgHom.toLinearMap.restrictScalars ℝ).map_smul t x

theorem map_primitive (π : A →⋆ₐ[ℂ] B) (H F : A) (t : ℝ) :
    π (primitive H F t) = primitive (π H) (π F) t := by
  let T : A →L[ℂ] B := ⟨π.toAlgHom.toLinearMap, continuous_rep π⟩
  have h := T.intervalIntegral_comp_comm ((continuous_flow H F).intervalIntegrable
    (μ := volume) 0 t)
  change (∫ u in (0 : ℝ)..t, π (flow H u F)) = π (primitive H F t) at h
  rw [← h]
  simp only [primitive, flow, map_mul, rep_exp π, map_real, map_smul]

/-- The representation commutes with the absolutely convergent filter integral. -/
theorem map_generator (π : A →⋆ₐ[ℂ] B) {p : ℕ} {s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {H : A} (hH : IsSelfAdjoint H) (F : A) :
    π (generator p s H F) = generator p s (π H) (π F) := by
  let T : A →L[ℂ] B := ⟨π.toAlgHom.toLinearMap, continuous_rep π⟩
  have h := T.integral_comp_comm (integrable_generator hp hs hH F)
  change (∫ t : ℝ, π (balancedKernel p s t • primitive H F t)) =
    π (generator p s H F) at h
  rw [← h]
  simp only [generator, map_real, map_primitive]

/-- No increase in the norm or range of the individual terms. -/
theorem HasTerms.map {V : Type*} [Fintype V] {D M : ℝ} {m : ℕ} {g : Geometry V D m}
    {𝔄 : LocalNet ℂ V A} {ℬ : LocalNet ℂ V B} {F : A}
    (h : HasTerms 𝔄 g M F) (π : A →⋆ₐ[ℂ] B)
    (hπ : ∀ S, ∀ T ∈ 𝔄.region S, π T ∈ ℬ.region S) :
    HasTerms ℬ g M (π F) := by
  obtain ⟨T, ht, rfl⟩ := h
  exact ⟨fun x ↦ π (T x), ⟨fun x ↦ IsSelfAdjoint.map π (ht.selfAdjoint x),
    fun x ↦ hπ _ _ (ht.mem x),
    fun x ↦ (NonUnitalStarAlgHom.norm_apply_le π (T x)).trans (ht.norm_le x)⟩, map_sum ..⟩

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  {p : ℕ} {s : ℝ} {H : ℝ → Matrix n n ℂ} {F U : Matrix n n ℂ}

theorem map_walk (π : Matrix n n ℂ →⋆ₐ[ℂ] Matrix k k ℂ)
    (hp : 1 ≤ p) (hs : 0 < s) (hH : ∀ t, (H t).IsHermitian) (F : Matrix n n ℂ)
    (d : ℝ) (j : ℕ) :
    π (walk p s H F d j) = walk p s (fun t ↦ π (H t)) (π F) d j := by
  induction j with
  | zero => rw [walk, walk, map_one]
  | succ j ih =>
    rw [walk, walk, map_mul, ih, hermitianUnitaryPath, hermitianUnitaryPath,
      rep_exp π, map_real, map_smul, map_generator π hp hs (hH _)]

/-- A spectral transport on the original system gives one on the larger system,
even if the ground space acquires a large degeneracy there. -/
theorem IsTransport.map (h : IsTransport p s H F U)
    (π : Matrix n n ℂ →⋆ₐ[ℂ] Matrix k k ℂ)
    (hp : 1 ≤ p) (hs : 0 < s) (hH : ∀ t, (H t).IsHermitian) :
    IsTransport p s (fun t ↦ π (H t)) (π F) (π U) := by
  obtain ⟨hu, φ, hφ, ht⟩ := h
  refine ⟨Unitary.map_mem π hu, φ, hφ, ?_⟩
  simpa only [Function.comp_def, map_walk π hp hs hH] using
    ((continuous_rep π).tendsto U).comp ht

end ManyBody.SpectralFlow

end
