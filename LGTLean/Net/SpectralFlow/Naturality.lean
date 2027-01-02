/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Locality
import LGTLean.Net.SpectralFlow.Transport

/-!
# The spectral flow under homomorphisms of algebras

Let `π : A → B` be a unital *-homomorphism of C*-algebras. The generator of the spectral flow is the
integral `generator p s H F = ∫ w(t) (∫₀ᵗ exp (i u H) F exp (-i u H) du) dt` with a fixed filter `w`
of index `p ≥ 1` and bandwidth `s > 0`. For self-adjoint `H` it satisfies
`π (generator p s H F) = generator p s (π H) (π F)`.

For Hermitian matrices `H t`, a direction `F`, a filter index `p` and a bandwidth `s`,
`IsTransport p s H F U` says that the unitary `U` is a limit, along uniform subdivisions of `[0, 1]`
with mesh tending to zero, of the ordered products of the exponentials `exp (i δ K_t)`. Here
`K_t = generator p s (H t) F` is the filtered generator of the spectral flow. For a homomorphism `π`
between matrix algebras it follows that `IsTransport p s H F U` implies
`IsTransport p s (π ∘ H) (π F) (π U)`, along the same subdivisions. If `π` maps the algebra of every
region into the algebra of the same region of a second net, then it also preserves the property that
an operator is a sum of terms of range one and norm at most `M` (`HasTerms`).

The example in view is `A ↦ A ⊗ 1`, which adds further degrees of freedom on which the Hamiltonian
does not act. The degeneracy of the bands changes, but a spectral hypothesis is only needed for the
original Hamiltonian.

## Main results

* `ManyBody.SpectralFlow.map_generator`, `ManyBody.SpectralFlow.map_walk`: the generator and the
  ordered products.
* `ManyBody.SpectralFlow.HasTerms.map`: the local terms.
* `ManyBody.SpectralFlow.IsTransport.map`: the transport.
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

/-- A unital *-homomorphism commutes with the integral `∫₀ᵗ exp (i u H) F exp (-i u H) du`. -/
theorem map_primitive (π : A →⋆ₐ[ℂ] B) (H F : A) (t : ℝ) :
    π (primitive H F t) = primitive (π H) (π F) t := by
  let T : A →L[ℂ] B := ⟨π.toAlgHom.toLinearMap, continuous_rep π⟩
  have h := T.intervalIntegral_comp_comm ((continuous_flow H F).intervalIntegrable
    (μ := volume) 0 t)
  change (∫ u in (0 : ℝ)..t, π (flow H u F)) = π (primitive H F t) at h
  rw [← h]
  simp only [primitive, flow, map_mul, rep_exp π, map_real, map_smul]

/-- For `p ≥ 1`, `s > 0` and self-adjoint `H`, a unital *-homomorphism `π` maps the generator of the
spectral flow at `H` in the direction `F` to the one at `π H` in the direction `π F`. -/
theorem map_generator (π : A →⋆ₐ[ℂ] B) {p : ℕ} {s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {H : A} (hH : IsSelfAdjoint H) (F : A) :
    π (generator p s H F) = generator p s (π H) (π F) := by
  let T : A →L[ℂ] B := ⟨π.toAlgHom.toLinearMap, continuous_rep π⟩
  have h := T.integral_comp_comm (integrable_generator hp hs hH F)
  change (∫ t : ℝ, π (balancedKernel p s t • primitive H F t)) =
    π (generator p s H F) at h
  rw [← h]
  simp only [generator, map_real, map_primitive]

/-- Let the *-homomorphism `π` map the algebra of every region of the net `𝔄` into the algebra of
the same region of the net `ℬ`. If `F` is a sum of terms of range one and norm at most `M` for `𝔄`,
then `π F` is one for `ℬ`. -/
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

/-- For Hermitian `H t`, a unital *-homomorphism of matrix algebras maps the ordered products of the
spectral flow along `H t` to those along `π (H t)`. -/
theorem map_walk (π : Matrix n n ℂ →⋆ₐ[ℂ] Matrix k k ℂ)
    (hp : 1 ≤ p) (hs : 0 < s) (hH : ∀ t, (H t).IsHermitian) (F : Matrix n n ℂ)
    (d : ℝ) (j : ℕ) :
    π (walk p s H F d j) = walk p s (fun t ↦ π (H t)) (π F) d j := by
  induction j with
  | zero => rw [walk, walk, map_one]
  | succ j ih =>
    rw [walk, walk, map_mul, ih, hermitianUnitaryPath, hermitianUnitaryPath,
      rep_exp π, map_real, map_smul, map_generator π hp hs (hH _)]

/-- If `U` is a transport along Hermitian `H t` in the direction `F`, then `π U` is a transport
along `π (H t)` in the direction `π F`, with the same filter, for every unital *-homomorphism `π` of
matrix algebras. -/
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
