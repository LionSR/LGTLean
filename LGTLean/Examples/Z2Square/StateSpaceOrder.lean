/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.SectorErasure
import LGTLean.Net.Band.ScalarCompression
import LGTLean.Examples.AbelianTrivialPhase
import LGTLean.Examples.Z2Square.LocalOrderPhases

/-!
# Local order for operators on the gauge state space

The link basis identifies the state space with the complex Euclidean
space of configurations. Under this identification the generators of
`LGT.Z2.squareAlgebra` are supported on their respective links. The norm
in `LGT.Z2.HasNormLE` is exactly the operator norm in this representation.

Consequently the uniform estimate on local measurements applies to the
entire algebra at once. There is no factor depending on the number of
links in a square. The change of sign of the second field is implemented
by `LGT.Z2.flipLinks`, which preserves each square algebra.
-/

open Matrix Finset ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement

variable {L : ℕ} [NeZero L]

local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝒞" => ℰ → ℤˣ
local notation "𝒳" => (fun _ : ℰ ↦ ℤˣ)
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒰" => (LinearEquiv.trans (linkEquiv L) (LinearEquiv.symm
  (WithLp.linearEquiv 2 ℂ (𝒞 → ℂ))))

private theorem inner_in_link_basis (φ ψ : 𝓗) :
    stateInner L φ ψ = ⟪𝒰 φ, 𝒰 ψ⟫_ℂ := by
  rw [stateInner_eq_sum, PiLp.inner_apply]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

private theorem hamiltonian_in_link_basis (κ b J s : ℝ) (φ : 𝓗) :
    𝒰 (twoFieldHamiltonian L κ b J s φ) =
      toEuclideanLin (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) (𝒰 φ) := by
  apply WithLp.ofLp_injective 2
  change linkFun _ = (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) *ᵥ linkFun φ
  rw [linkFun_twoFieldHamiltonian, Matrix.neg_mulVec, fieldMatrix]

/-- Every operator of the square algebra is represented by a matrix on
the same support. No bound on a sum of coefficients is required. -/
theorem exists_supported_of_squareAlgebra {x : ZMod L × ZMod L} {r : ℕ}
    {D : Finset ℰ} (hD : ∀ e, InSquare x r e → e ∈ D)
    {O : Module.End ℂ 𝓗} (hO : O ∈ squareAlgebra x r) :
    ∃ A ∈ supportedOperators 𝒳 D, ∀ φ : 𝓗, linkFun (O φ) = A *ᵥ linkFun φ := by
  rw [squareAlgebra] at hO
  let P (O : Module.End ℂ 𝓗) : Prop :=
    ∃ A ∈ supportedOperators 𝒳 D, ∀ φ : 𝓗, linkFun (O φ) = A *ᵥ linkFun φ
  refine Algebra.adjoin_induction (R := ℂ) (A := Module.End ℂ 𝓗) (p := fun O _ ↦ P O)
    ?_ ?_ ?_ ?_ hO
  · rintro _ ⟨e, he, rfl | rfl⟩
    · refine ⟨diagonal (fun g : 𝒞 ↦ ((g e : ℤ) : ℂ)), ?_, fun φ ↦ ?_⟩
      · exact ManyBody.diagonal_mem_supportedOperators (X := 𝒳)
          (f := fun g ↦ ((g e : ℤ) : ℂ)) fun _ _ h ↦ by rw [h e (hD e he)]
      · funext g
        rw [linkFun_linkZ, mulVec_diagonal]
    · refine ⟨AbelianFields.insMatrix 1 (Pi.mulSingle e (-1)), ?_, fun φ ↦ ?_⟩
      · refine AbelianFields.insMatrix_mem_supported fun f hf ↦ ?_
        exact Pi.mulSingle_eq_of_ne (show f ≠ e from fun h ↦ hf (h ▸ hD e he)) _
      · funext g
        simp only [linkFun_linkX, Matrix.mulVec, dotProduct, AbelianFields.insMatrix,
          of_apply, AbelianFields.linkPhase_one, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, ite_true]
  · intro c
    refine ⟨c • 1, StarSubalgebra.smul_mem _ (one_mem _) _, fun φ ↦ ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      linkFun_smul, smul_mulVec, one_mulVec]
  · rintro P' Q _ _ ⟨A, hA, hP⟩ ⟨B, hB, hQ⟩
    refine ⟨A + B, add_mem hA hB, fun φ ↦ ?_⟩
    rw [LinearMap.add_apply, add_mulVec, ← hP, ← hQ]
    exact map_add (linkEquiv L) _ _
  · rintro P' Q _ _ ⟨A, hA, hP⟩ ⟨B, hB, hQ⟩
    refine ⟨A * B, mul_mem hA hB, fun φ ↦ ?_⟩
    rw [mul_apply_eq_comp, hP, hQ, mulVec_mulVec]

/-- The state-space norm bound controls the matrix norm without a
dimension-dependent loss. -/
theorem HasNormLE.norm_matrix_le {O : Module.End ℂ 𝓗} {B : ℝ} (h : HasNormLE O B)
    (hB : 0 ≤ B) {A : Matrix 𝒞 𝒞 ℂ} (hA : ∀ φ : 𝓗, linkFun (O φ) = A *ᵥ linkFun φ) :
    ‖A‖ ≤ B := by
  refine l2_opNorm_le_of_forall hB fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := linkFun_surjective (V := ZMod L × ZMod L) x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← hA, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h φ

variable {v : Fin 4 → EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)}
  {κ b J s h C c E₀ δ Δ η : ℝ} {E : Fin 4 → ℝ} {k : ℕ}

private theorem low_states_in_link_basis
    (hg : IsGappedVacua (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hwidth : δ ≤ C * Real.exp (-(c * L)))
    (heig : ∀ i, toEuclideanLin (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) (v i) =
      (E i : ℂ) • v i ∧ E₀ ≤ E i ∧ E i ≤ E₀ + δ) :
    IsLowStates L κ b J s C c Δ (fun i ↦ (𝒰).symm (v i)) := by
  refine ⟨fun i j ↦ ?_, E₀, E, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [inner_in_link_basis, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact orthonormal_iff_ite.mp hg.orthonormal _ _
  · apply (𝒰).injective
    rw [hamiltonian_in_link_basis, map_smul, LinearEquiv.apply_symm_apply, (heig i).1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (heig i).2.1)]
    linarith [(heig i).2.2]
  · intro φ hφ μ hμ
    have hu : 𝒰 φ ≠ 0 := fun h ↦ hφ ((𝒰).injective (h.trans (map_zero _).symm))
    have he : toEuclideanLin (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) (𝒰 φ) =
        μ • 𝒰 φ := by
      rw [← hamiltonian_in_link_basis, hμ, map_smul]
    have hr : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.mp
      ((isSymmetric_toEuclideanLin_iff.mpr hg.isHermitian).conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hu⟩))
    refine ⟨μ.re, hr.symm, or_iff_not_imp_right.mpr fun hlow ↦ ?_⟩
    have hmem := hg.low_eigenvector_mem (lt_of_not_ge hlow) (he.trans (by rw [hr]))
    have hmap := Submodule.mem_map_of_mem (f := (𝒰).symm.toLinearMap) hmem
    rw [Submodule.map_span, ← Set.range_comp, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at hmap
    exact hmap

private theorem nearly_scalar_in_link_basis
    (ho : Orthonormal ℂ v) (hη : 0 ≤ η) {x : ZMod L × ZMod L} {r : ℕ}
    (hvis : ∀ D : Finset ℰ, (∀ e ∈ D, InSquare x r e) →
      HasDistinguishabilityLE (Submodule.span ℂ (Set.range v)) (supportedOperators 𝒳 D) η)
    {O : Module.End ℂ 𝓗} (hO : O ∈ squareAlgebra x r) {B : ℝ} (hB : 0 ≤ B)
    (hOB : HasNormLE O B) :
    IsNearlyScalar (fun i ↦ (𝒰).symm (v i)) O (B * (4 * η)) := by
  classical
  let D := univ.filter (InSquare x r)
  obtain ⟨A, hA, he⟩ := exists_supported_of_squareAlgebra (D := D)
    (fun e h ↦ mem_filter.mpr ⟨mem_univ _, h⟩) hO
  have hmem (i) : v i ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨z, hz⟩ := (hvis D fun _ h ↦ (mem_filter.mp h).2).scalar_matrix_elements
    hη (hmem 0) (ho.1 _) hA
  have hU (φ : 𝓗) : 𝒰 (O φ) = toEuclideanLin A (𝒰 φ) :=
    WithLp.ofLp_injective 2 (he φ)
  refine ⟨z, fun i j ↦ ?_⟩
  rw [inner_in_link_basis, hU, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hi := hz (v i) (hmem i) (ho.1 i) (v j) (hmem j) (ho.1 j)
  rw [orthonormal_iff_ite.mp ho, mul_ite, mul_one, mul_zero] at hi
  rw [mul_comm B]
  exact hi.trans (mul_le_mul_of_nonneg_left (hOB.norm_matrix_le hB he) (by positivity))

/-- A single choice of low states transforms every bound on local
measurements in the band, at any square size and accuracy, into a bound
on arbitrary operators. The states are fixed before the region, the
operator and the measurement error are chosen. -/
theorem exists_stateSpace_order_uniform
    (hg : IsGappedVacua (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hwidth : δ ≤ C * Real.exp (-(c * L)))
    (heig : ∀ i, toEuclideanLin (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) (v i) =
      (E i : ℂ) • v i ∧ E₀ ≤ E i ∧ E i ≤ E₀ + δ)
    (hh : h = s ∨ h = -s) :
    ∃ ψ : Fin 4 → 𝓗, IsLowStates L κ b J h C c Δ ψ ∧
      ∀ {η : ℝ}, 0 ≤ η → ∀ {r : ℕ} {x : ZMod L × ZMod L},
        (∀ D : Finset ℰ, (∀ e ∈ D, InSquare x r e) →
          HasDistinguishabilityLE (Submodule.span ℂ (Set.range v)) (supportedOperators 𝒳 D) η) →
        ∀ O ∈ squareAlgebra x r, ∀ B : ℝ, 0 ≤ B →
          HasNormLE O B → IsNearlyScalar ψ O (B * (4 * η)) := by
  have hlow := low_states_in_link_basis hg hwidth heig
  rcases hh with rfl | rfl
  · exact ⟨_, hlow, fun {_} hη {_ _} hvis _ hO _ hB hOB ↦
      nearly_scalar_in_link_basis hg.orthonormal hη hvis hO hB hOB⟩
  · refine ⟨_, hlow.flip, fun {_} hη {_ _} hvis O hO B hB hOB ↦ ?_⟩
    obtain ⟨P, hP, hPB, hflip⟩ := exists_on_square_of_generators flipLinks
      stateInner_flipLinks (flip_square_generators le_rfl) hO hOB
    obtain ⟨z, hz⟩ := nearly_scalar_in_link_basis hg.orthonormal hη hvis hP hB hPB
    refine ⟨z, fun i j ↦ ?_⟩
    rw [← hflip, stateInner_flipLinks]
    exact hz i j

/-- **Local order in the state space, for both signs of the second field.**
The low states work simultaneously for all the indicated squares, as in
`LGT.Z2.HasUniformLocalOrder`. The bound has one constant for all sizes
satisfying `L ≤ k * (L - r)`. This is a quantitative form of TQO-1 in
Bravyi, Hastings and Michalakis, arXiv:1001.0344, §2.2. -/
theorem exists_stateSpace_order_of_distinguishability
    (hg : IsGappedVacua (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hwidth : δ ≤ C * Real.exp (-(c * L)))
    (heig : ∀ i, toEuclideanLin (-((fieldMatrix L κ b J s).map ((↑) : ℝ → ℂ))) (v i) =
      (E i : ℂ) • v i ∧ E₀ ≤ E i ∧ E i ≤ E₀ + δ)
    (hη : 0 ≤ η)
    (hvis : ∀ r, L ≤ k * (L - r) → ∀ x, ∀ D : Finset ℰ, (∀ e ∈ D, InSquare x r e) →
      HasDistinguishabilityLE (Submodule.span ℂ (Set.range v)) (supportedOperators 𝒳 D) η)
    (hh : h = s ∨ h = -s) :
    ∃ ψ : Fin 4 → 𝓗, IsLowStates L κ b J h C c Δ ψ ∧
      ∀ r, L ≤ k * (L - r) → ∀ x, ∀ O ∈ squareAlgebra x r, ∀ B : ℝ, 0 ≤ B →
        HasNormLE O B → IsNearlyScalar ψ O (B * (4 * η)) := by
  obtain ⟨ψ, hlow, htest⟩ := exists_stateSpace_order_uniform hg hwidth heig hh
  exact ⟨ψ, hlow, fun r hr x ↦ htest hη (hvis r hr x)⟩

end LGT.Z2
