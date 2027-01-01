/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFock
import LGTLean.Reduction.Digital.ZNGaugeMatter

/-!
# Second quantization of diagonal matrices as exponentials

The gauge transformation of a site of fermions with colours `n` is the second quantization `Λ(M)`
of the representation matrix `M` (`LGT.FermionFock.matter`). For a diagonal matrix
`M = diag(e^{z_a})` it is the exponential of a combination of the number operators,
`Λ(M) = e^{Σ_a z_a ψ†_a ψ_a}`, a product of one-body phases. This is the form in which the
interactions `𝒰_W` of digital quantum simulation are written: Zohar, Farace, Reznik and Cirac,
arXiv:1607.08121, lines 613–639, and Bender, Zohar, Farace and Cirac, arXiv:1804.02082,
"Gauge-matter interactions" (`𝒰_{W,p}`).

The exponential is taken in the image of the operators of the site under a homomorphism of
algebras `φ` to a complete normed algebra, for example the matrices in the occupation basis.

## Main results

* `LGT.FermionFock.secondQ_diagonal_mulSingle` — `Λ(diag(1, …, w, …, 1)) = 1 + (w - 1) ψ†_a ψ_a`.
* `LGT.FermionFock.map_secondQ_diagonal_exp` — `Λ(diag(e^{z_a})) = e^{Σ_a z_a ψ†_a ψ_a}`.
-/

open CliffordAlgebra NormedSpace

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The phase of one colour**: `Λ(diag(1, …, w, …, 1)) = 1 + (w - 1) ψ†_a ψ_a`, with `w` at the
colour `a`. -/
theorem secondQ_diagonal_mulSingle (a : n) (w : ℂ) :
    secondQ (Matrix.diagonal (Pi.mulSingle a w)) = 1 + (w - 1) • number a := by
  refine LinearMap.ext fun x ↦ ?_
  change secondQ (Matrix.diagonal (Pi.mulSingle a w)) x =
    x + (w - 1) • (ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ)) * c a x)
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h : c a (algebraMap ℂ (Fock n) r) = 0 := contractLeft_algebraMap (Q := 0) (coord a) r
    rw [h, mul_zero, smul_zero, add_zero]
    exact AlgHom.commutes (ExteriorAlgebra.map
      (Matrix.toLin' (Matrix.diagonal (Pi.mulSingle a w)))) r
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, mul_add, smul_add]
    abel
  | ι_mul x m hx =>
    have hm : Matrix.toLin' (Matrix.diagonal (Pi.mulSingle a w)) m =
        m + ((w - 1) * m a) • Pi.single a (1 : ℂ) := by
      ext b
      rcases eq_or_ne b a with rfl | hb
      · simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_diagonal,
          Pi.mulSingle_eq_same, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        ring
      · simp [Matrix.mulVec_diagonal, hb]
    have h₁ : ExteriorAlgebra.ι ℂ m * ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ)) =
        -(ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ)) * ExteriorAlgebra.ι ℂ m) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    change secondQ _ (ExteriorAlgebra.ι ℂ m * x) = ExteriorAlgebra.ι ℂ m * x + (w - 1) •
      (ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ)) * c a (ExteriorAlgebra.ι ℂ m * x))
    rw [secondQ_apply, map_mul, ← secondQ_apply _ x, hx, ExteriorAlgebra.map_apply_ι, hm, c_ι_mul,
      map_add, map_smul, add_mul, mul_add, mul_add, mul_smul_comm, ← mul_assoc, h₁, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero,
      smul_zero, add_zero, mul_sub, mul_smul_comm, smul_sub, neg_mul, smul_neg, mul_smul,
      ← mul_assoc]
    abel

/-- The second quantization of a diagonal matrix is the product of the phases of the colours. -/
theorem secondQ_diagonal_mul (d d' : n → ℂ) :
    secondQ (Matrix.diagonal (d * d')) =
      secondQ (Matrix.diagonal d) * secondQ (Matrix.diagonal d') := by
  rw [← secondQ_mul, Matrix.diagonal_mul_diagonal']
  rfl

/-- **The gauge transformation by a diagonal matrix is the exponential of the numbers of
fermions**: `Λ(diag(e^{z_a})) = e^{Σ_a z_a ψ†_a ψ_a}`, in the image under any homomorphism `φ` to a
complete normed algebra. Source: arXiv:1607.08121, lines 613–639. -/
theorem map_secondQ_diagonal_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (φ : Module.End ℂ (Fock n) →ₐ[ℂ] 𝔸) (z : n → ℂ) :
    φ (secondQ (Matrix.diagonal fun a ↦ Complex.exp (z a))) = exp (∑ a, z a • φ (number a)) := by
  have hnum : ∀ a b : n, Commute (number a) (number b) := fun a b ↦ by
    rcases eq_or_ne a b with rfl | h
    · exact Commute.refl _
    · exact (commute_number_cdag h).mul_right (commute_number_c h)
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have key : ∀ s : Finset n, φ (secondQ (Matrix.diagonal fun a ↦
      if a ∈ s then Complex.exp (z a) else 1)) = exp (∑ a ∈ s, z a • φ (number a)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [secondQ_one]
    | insert a s ha ih =>
      have hd : (fun b ↦ if b ∈ insert a s then Complex.exp (z b) else 1) =
          Pi.mulSingle a (Complex.exp (z a)) * fun b ↦ if b ∈ s then Complex.exp (z b) else 1 := by
        funext b
        rcases eq_or_ne b a with rfl | hb
        · simp [ha]
        · simp [hb]
      have hc : Commute (z a • φ (number a)) (∑ b ∈ s, z b • φ (number b)) :=
        Commute.sum_right _ _ _ fun b _ ↦ (((hnum a b).map φ).smul_left _).smul_right _
      have hi : IsIdempotentElem (φ (number a)) := by
        rw [IsIdempotentElem, ← map_mul, number_mul_self]
      rw [Finset.sum_insert ha, exp_add_of_commute hc, ← ih, hd, secondQ_diagonal_mul, map_mul,
        secondQ_diagonal_mulSingle, Digital.exp_smul_of_isIdempotentElem hi, map_add, map_one,
        map_smul]
  simpa using key Finset.univ

end FermionFock

end LGT
