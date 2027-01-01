/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PaddedSites
import QICLean.Channel.Dilation.ChronologicalGarbage

/-!
# Testing a pure state after discarding local registers

Split each site into a system and a register. The registers can have
different dimensions. At the output their joint state can be entangled.

The probability of finding a given unit vector on the system alone is
a squared norm on the registers. An upper bound for the squared overlap
with the target tensored with **every** pure register vector bounds this
probability, without a factor for the dimension of the registers.

This uses the site splitting and operator inclusion of
`LGTLean.Net.PoissonWordOmissionSites` and belongs with them in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} {X Y Z : V → Type*} (e : ∀ v, Z v ≃ X v × Y v)

local notation "𝓧" => Config X
local notation "𝓨" => Config Y
local notation "𝓩" => Config Z

/-- Tensor the system with a fixed, possibly entangled, register vector. -/
def withRegisters (a : EuclideanSpace ℂ 𝓨) :
    EuclideanSpace ℂ 𝓧 →ₗ[ℂ] EuclideanSpace ℂ 𝓩 where
  toFun x := WithLp.toLp 2 fun z ↦ euclideanTensorVector x a (splitSites e z)
  map_add' x y := by
    ext z
    exact add_mul _ _ _
  map_smul' c x := by
    ext z
    exact mul_assoc _ _ _

theorem withRegisters_apply (a : EuclideanSpace ℂ 𝓨) (x : EuclideanSpace ℂ 𝓧) (z : 𝓩) :
    withRegisters e a x z = x (splitSites e z).1 * a (splitSites e z).2 := rfl

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem norm_withRegisters (a : EuclideanSpace ℂ 𝓨) (x : EuclideanSpace ℂ 𝓧) :
    ‖withRegisters e a x‖ = ‖x‖ * ‖a‖ := by
  rw [← norm_euclideanTensorVector]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← (splitSites e).sum_comp]
  rfl

/-- The remaining amplitudes after projection onto the system vector `x`. -/
def registerOutcome (z : EuclideanSpace ℂ 𝓩) (x : EuclideanSpace ℂ 𝓧) :
    EuclideanSpace ℂ 𝓨 :=
  WithLp.toLp 2 fun b ↦ ∑ i, z ((splitSites e).symm (i, b)) * star (x i)

/-- Squared fidelity of a pure target against the output after discarding the registers. -/
def fidelityAfterDiscard (z : EuclideanSpace ℂ 𝓩) (x : EuclideanSpace ℂ 𝓧) : ℝ :=
  ‖registerOutcome e z x‖ ^ 2

theorem inner_registerOutcome (a : EuclideanSpace ℂ 𝓨) (z : EuclideanSpace ℂ 𝓩)
    (x : EuclideanSpace ℂ 𝓧) :
    ⟪withRegisters e a x, z⟫_ℂ = ⟪a, registerOutcome e z x⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, ← (splitSites e).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [Pi.star_apply, withRegisters_apply, Equiv.apply_symm_apply, registerOutcome,
    WithLp.ofLp_toLp, sum_mul, star_mul]
  exact sum_congr rfl fun i _ ↦ by ring

omit [∀ v, Fintype (Z v)] in
/-- The density matrix on the system has the indicated diagonal element in the
direction `x`. Neither vector needs to be normalized in this identity. -/
theorem partialTraceRight_registerOutcome [∀ v, DecidableEq (X v)]
    (z : EuclideanSpace ℂ 𝓩) (x : EuclideanSpace ℂ 𝓧) :
    let ρ := ((euclideanOuterProduct z z).submatrix (splitSites e).symm
      (splitSites e).symm).partialTraceRight
    ⟪x, toEuclideanLin ρ x⟫_ℂ = (fidelityAfterDiscard e z x : ℂ) := by
  intro ρ
  change _ = (RCLike.ofReal (fidelityAfterDiscard e z x) : ℂ)
  rw [fidelityAfterDiscard, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (ρ *ᵥ x.ofLp) ⬝ᵥ star x.ofLp = _
  simp only [dotProduct, mulVec, ρ, partialTraceRight_apply, submatrix_apply,
    euclideanOuterProduct, vecMulVec_apply, registerOutcome, WithLp.ofLp_toLp, Pi.star_apply,
    star_sum, star_mul, star_star, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs => enter [2, j]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- No dimension factor is lost by discarding registers. -/
theorem fidelityAfterDiscard_le {z : EuclideanSpace ℂ 𝓩} {x : EuclideanSpace ℂ 𝓧}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a : EuclideanSpace ℂ 𝓨, ‖a‖ = 1 → ‖⟪z, withRegisters e a x⟫_ℂ‖ ^ 2 ≤ δ) :
    fidelityAfterDiscard e z x ≤ δ := by
  let y := registerOutcome e z x
  by_cases hy : y = 0
  · simpa only [fidelityAfterDiscard, show registerOutcome e z x = 0 from hy,
      norm_zero, zero_pow two_ne_zero] using hδ
  have hn := norm_pos_iff.mpr hy
  let a := (‖y‖⁻¹ : ℝ) • y
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hu := h a ha
  rw [norm_inner_symm, inner_registerOutcome] at hu
  have he : ‖⟪a, y⟫_ℂ‖ = ‖y‖ := by
    unfold a
    rw [← Complex.coe_smul, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg hn.le]
    field_simp
  exact (congrArg (· ^ 2) he.symm).trans_le hu

section Operators

variable [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] [∀ v, DecidableEq (Z v)]

/-- The system operator tensored with the identity, as a unital star homomorphism. -/
def padHom : Matrix 𝓧 𝓧 ℂ →⋆ₐ[ℂ] Matrix 𝓩 𝓩 ℂ where
  toFun := padOperator e
  map_zero' := by ext; simp [padOperator_apply]
  map_one' := padOperator_one e
  map_add' A B := by ext; simp [padOperator_eq_ite, ite_add_ite]
  map_mul' := padOperator_mul e
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← padOperator_one e]
    ext
    simp [padOperator_eq_ite]
  map_star' A := by
    ext i j
    rw [Matrix.star_apply, padOperator_eq_ite, padOperator_eq_ite, Matrix.star_apply]
    split_ifs with h h' <;> simp_all [eq_comm]

theorem padHom_apply (A : Matrix 𝓧 𝓧 ℂ) : padHom e A = padOperator e A := rfl

theorem padHom_withRegisters (A : Matrix 𝓧 𝓧 ℂ) (a : EuclideanSpace ℂ 𝓨)
    (x : EuclideanSpace ℂ 𝓧) :
    toEuclideanLin (padHom e A) (withRegisters e a x) = withRegisters e a (toEuclideanLin A x) := by
  ext z
  change ((padOperator e A) *ᵥ (withRegisters e a x).ofLp) z =
    (A *ᵥ x.ofLp) (splitSites e z).1 * a (splitSites e z).2
  rw [mulVec, dotProduct, ← (splitSites e).symm.sum_comp, Fintype.sum_prod_type,
    mulVec, dotProduct, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [padOperator_eq_ite, Equiv.apply_symm_apply, withRegisters_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, mul_assoc]

/-- A system operator can be passed from the joint state to the test vector. -/
theorem registerOutcome_padHom (A : Matrix 𝓧 𝓧 ℂ) (z : EuclideanSpace ℂ 𝓩)
    (x : EuclideanSpace ℂ 𝓧) :
    registerOutcome e (toEuclideanLin (padHom e A) z) x =
      registerOutcome e z (toEuclideanLin (star A) x) := by
  refine ext_inner_left ℂ fun a ↦ ?_
  rw [← inner_registerOutcome, ← inner_registerOutcome, ← padHom_withRegisters, map_star,
    star_eq_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Rotating both the system and the test by the same unitary leaves the
probability of a successful test unchanged. -/
theorem fidelityAfterDiscard_padHom {U : Matrix 𝓧 𝓧 ℂ} (hU : U ∈ unitary _)
    (z : EuclideanSpace ℂ 𝓩) (x : EuclideanSpace ℂ 𝓧) :
    fidelityAfterDiscard e (toEuclideanLin (padHom e U) z) (toEuclideanLin U x) =
      fidelityAfterDiscard e z x := by
  have h : toEuclideanLin 1 x = x := by
    apply WithLp.ofLp_injective 2
    exact one_mulVec _
  rw [fidelityAfterDiscard, registerOutcome_padHom, ← toEuclideanLin_mul_apply,
    Unitary.star_mul_self_of_mem hU, h]
  rfl

end Operators

end ManyBody

end
