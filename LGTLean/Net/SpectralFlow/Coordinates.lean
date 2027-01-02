/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.WindowBasis

/-!
# Low-energy families of an operator and of its matrix

Let `V` be a complex vector space with a linear isomorphism `F : V ≃ (n → ℂ)` onto the functions on
a finite set. An endomorphism `O` of `V` has the matrix `coordinateMatrix F O` with
`coordinateMatrix F O *ᵥ F x = F (O x)`. The scalar product of `x, y ∈ V` is taken to be
`star (F x) ⬝ᵥ F y`, without an inner product structure on `V`.

`LGT.IsLowFamily H ψ e δ g` says that the functions `ψ i` are orthonormal eigenfunctions of the
matrix `H` with eigenvalues within `δ` of `e`, and that every eigenfunction outside their span has a
real eigenvalue at least `e + g`. If `F (O x) = H *ᵥ F x - K F x` with a real constant `K`, then
vectors `ψ i ∈ V` have this property for `O`, for some `e`, if and only if their coordinate
functions have it for `H`, for some `e`. The constants `δ` and `g` are the same.

## Main definitions

* `LGT.coordinateMatrix`: the isomorphism of algebras `O ↦ coordinateMatrix F O`.

## Main results

* `LGT.exists_isLowFamily_iff`: low families under a change of coordinates and an energy shift.
-/

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT

variable {n V : Type*} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
  (F : V ≃ₗ[ℂ] (n → ℂ))

/-- The isomorphism of algebras that sends an endomorphism of `V` to its matrix in the coordinates
given by `F`. -/
def coordinateMatrix : Module.End ℂ V ≃ₐ[ℂ] Matrix n n ℂ :=
  (F.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

/-- The matrix of `O` acts on the coordinates of `x` by `coordinateMatrix F O *ᵥ F x = F (O x)`. -/
theorem coordinateMatrix_mulVec (O : Module.End ℂ V) (x : V) :
    coordinateMatrix F O *ᵥ F x = F (O x) := by
  change LinearMap.toMatrix' (F.conj O) *ᵥ F x = _
  rw [LinearMap.toMatrix'_mulVec]
  change F (O (F.symm (F x))) = _
  rw [F.symm_apply_apply]

/-- If `F (O x) = H *ᵥ F x` for all `x`, then `H` is the matrix of `O`. -/
theorem coordinateMatrix_ext {O : Module.End ℂ V} {H : Matrix n n ℂ}
    (h : ∀ x, F (O x) = H *ᵥ F x) : coordinateMatrix F O = H := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x, hx⟩ := F.surjective (Pi.single i 1)
  rw [← hx, coordinateMatrix_mulVec, h]

/-- If `∑ i, |F (O x) i| ^ 2 ≤ b ^ 2 ∑ i, |F x i| ^ 2` for all `x`, with `b ≥ 0`, then the matrix of
`O` has operator norm at most `b`. -/
theorem norm_coordinateMatrix_le {O : Module.End ℂ V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, ∑ i, ‖F (O x) i‖ ^ 2 ≤ b ^ 2 * ∑ i, ‖F x i‖ ^ 2) :
    ‖coordinateMatrix F O‖ ≤ b := by
  let L := toEuclideanCLM (n := n) (𝕜 := ℂ)
  refine (L _).opNorm_le_bound hb fun v ↦ ?_
  obtain ⟨x, hx⟩ := F.surjective v.ofLp
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ i, ‖(coordinateMatrix F O *ᵥ v.ofLp) i‖ ^ 2 ≤ b ^ 2 * ∑ i, ‖v.ofLp i‖ ^ 2
  rw [← hx, coordinateMatrix_mulVec]
  exact h x

/-- If `O` preserves the scalar product `star (F x) ⬝ᵥ F y`, then its matrix is unitary. -/
theorem coordinateMatrix_unitary {O : Module.End ℂ V}
    (h : ∀ x y, star (F (O x)) ⬝ᵥ F (O y) = star (F x) ⬝ᵥ F y) :
    coordinateMatrix F O ∈ Matrix.unitaryGroup n ℂ := by
  let U := coordinateMatrix F O
  rw [Matrix.mem_unitaryGroup_iff']
  have h1 (x y : n → ℂ) : star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
    obtain ⟨a, rfl⟩ := F.surjective x
    obtain ⟨b, rfl⟩ := F.surjective y
    dsimp [U]
    rw [coordinateMatrix_mulVec, coordinateMatrix_mulVec, h]
  ext i j
  have h2 := h1 (Pi.single i 1) (Pi.single j 1)
  simpa [star_eq_conjTranspose, Matrix.mul_apply, dotProduct, Matrix.one_apply, U,
    Pi.single_apply, eq_comm] using h2

variable {O : Module.End ℂ V} {H : Matrix n n ℂ} {K δ g : ℝ} {d : ℕ}

omit [DecidableEq n] in
/-- **Low families under a change of coordinates and a shift of the energy.** Let
`F (O x) = H *ᵥ F x - K F x` for all `x`, with a real `K`. The coordinate functions of the `ψ i`
form a low family of `H` with the parameters `δ`, `g` for some centre `e` if and only if the `ψ i`
are orthonormal for `star (F x) ⬝ᵥ F y`, and for some centre `e` they are eigenvectors of `O` with
real eigenvalues within `δ` of `e`, while every eigenvector of `O` outside their span has a real
eigenvalue at least `e + g`. -/
theorem exists_isLowFamily_iff (hF : ∀ x, F (O x) = H *ᵥ F x - (K : ℂ) • F x)
    (ψ : Fin d → V) :
    (∃ e, IsLowFamily H (fun i ↦ F (ψ i)) e δ g) ↔
      (∀ i j, star (F (ψ i)) ⬝ᵥ F (ψ j) = if i = j then 1 else 0) ∧
      ∃ (e : ℝ) (E : Fin d → ℝ), (∀ i, O (ψ i) = (E i : ℂ) • ψ i ∧ |E i - e| ≤ δ) ∧
        ∀ x, x ≠ 0 → ∀ μ : ℂ, O x = μ • x →
          ∃ r : ℝ, μ = r ∧ (x ∈ Submodule.span ℂ (Set.range ψ) ∨ e + g ≤ r) := by
  have key (x : V) (z : ℂ) : O x = z • x ↔ H *ᵥ F x = (z + K) • F x := by
    rw [← F.injective.eq_iff, hF, map_smul, add_smul, sub_eq_iff_eq_add]
  have hs (x : V) : F x ∈ Submodule.span ℂ (Set.range fun i ↦ F (ψ i)) ↔
      x ∈ Submodule.span ℂ (Set.range ψ) := by
    have h1 : (Set.range fun i ↦ F (ψ i)) = F.toLinearMap '' Set.range ψ := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image]
    exact ⟨fun ⟨y, h2, h3⟩ ↦ F.injective h3 ▸ h2, fun h ↦ ⟨x, h, rfl⟩⟩
  constructor
  · rintro ⟨e, ho, ⟨E, hE⟩, he⟩
    refine ⟨ho, e - K, fun i ↦ E i - K, fun i ↦ ⟨(key _ _).2 ?_, ?_⟩, fun x hx μ hμ ↦ ?_⟩
    · push_cast
      rw [sub_add_cancel]
      exact (hE i).1
    · rw [sub_sub_sub_cancel_right]
      exact (hE i).2
    obtain ⟨r, hr, h⟩ := he (F x) (fun h ↦ hx (F.map_eq_zero_iff.1 h)) _ ((key _ _).1 hμ)
    exact ⟨r - K, by push_cast; rw [← hr, add_sub_cancel_right],
      h.imp (hs x).1 fun h' ↦ by linarith⟩
  · rintro ⟨ho, e, E, hE, he⟩
    refine ⟨e + K, ho, ⟨fun i ↦ E i + K, fun i ↦ ⟨?_, ?_⟩⟩, fun f hf μ hμ ↦ ?_⟩
    · push_cast
      exact (key _ _).1 (hE i).1
    · rw [add_sub_add_right_eq_sub]
      exact (hE i).2
    obtain ⟨x, rfl⟩ := F.surjective f
    obtain ⟨r, hr, h⟩ := he x (fun h ↦ hf (by rw [h, map_zero])) (μ - K)
      ((key _ _).2 (by rwa [sub_add_cancel]))
    exact ⟨r + K, by push_cast; rw [← hr, sub_add_cancel],
      h.imp (hs x).2 fun h' ↦ by linarith⟩

end LGT

end
