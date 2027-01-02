/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# An eigenbasis of the even functions and spectral sums

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In the library `hM.realCoefficient f i` is the scalar product of `f` with the
`i`-th vector of a fixed orthonormal eigenbasis of a symmetric matrix `M`.

Ground state correlations at two times are defined by sums over this eigenbasis of `M` on all
functions of the spins, whose vectors need not have a definite parity under the flip of all spins.
To count even states only, one needs these sums in terms of an orthonormal eigenbasis of the even
functions. For a symmetric matrix `M`, a function `F` of its eigenvalues and eigenvectors `v_j` with
eigenvalues `e_j` such that `f = ∑_j ⟨f, v_j⟩ v_j`, one has
`∑_i F(E_i) ⟨f, ψ_i⟩² = ∑_j F(e_j) ⟨f, v_j⟩²`, where `ψ_i` is the eigenbasis and `E_i` its
eigenvalues. Eigenvalues may be degenerate.

## Main definitions

* `LGT.Ising.Boundary.IsEvenResolution`: an orthonormal eigenbasis of the even functions.

## Main results

* `LGT.Ising.Boundary.weighted_coeff`: the identity for spectral sums.
* `LGT.Ising.Boundary.exists_even_resolution`: existence of the basis.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2

section RealSums

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] {M : Matrix X X ℝ}

/-- If an eigenvector `v` of a symmetric matrix with eigenvalue `e` has a nonzero coefficient at the
`i`-th vector of the eigenbasis, then the `i`-th eigenvalue is `e`. -/
theorem coeff_eigenvalue (hM : M.IsHermitian) {v : X → ℝ} {e : ℝ} (hv : M *ᵥ v = e • v)
    (i : X) (hi : hM.realCoefficient v i ≠ 0) : hM.eigenvalues i = e := by
  have he : hM.eigenfunction i ᵥ* M = hM.eigenvalues i • hM.eigenfunction i := by
    have h := vecMul_transpose M (hM.eigenfunction i)
    rwa [hM.isSymm.eq, hM.mulVec_eigenfunction] at h
  have h := dotProduct_mulVec (hM.eigenfunction i) M v
  rw [hv, he, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  exact mul_right_cancel₀ hi h.symm

/-- Let `M` be a real symmetric matrix, `F` a function of its eigenvalues and `v_j` eigenvectors
with eigenvalues `e_j`. If `f = ∑_j ⟨f, v_j⟩ v_j`, then
`∑_i F(E_i) ⟨f, ψ_i⟩² = ∑_j F(e_j) ⟨f, v_j⟩²` for the orthonormal eigenbasis `ψ_i` with eigenvalues
`E_i`. -/
theorem weighted_coeff (hM : M.IsHermitian) (F : ℝ → ℝ)
    (v : J → X → ℝ) (e : J → ℝ) (he : ∀ j, M *ᵥ v j = e j • v j)
    (f : X → ℝ) (hf : ∀ U, ∑ j, (∑ W, f W * v j W) * v j U = f U) :
    ∑ i, F (hM.eigenvalues i) * hM.realCoefficient f i ^ 2 =
      ∑ j, F (e j) * (∑ U, f U * v j U) ^ 2 := by
  let c j := ∑ U, f U * v j U
  have h₁ (i) : hM.realCoefficient f i = ∑ j, c j * hM.realCoefficient (v j) i := by
    simp only [IsHermitian.realCoefficient, mul_sum]
    rw [sum_comm (s := (univ : Finset J))]
    refine sum_congr rfl fun U _ ↦ ?_
    have h := congrArg (fun x ↦ hM.eigenfunction i U * x) (hf U)
    rw [mul_sum] at h
    exact h.symm.trans (sum_congr rfl fun j _ ↦ mul_left_comm _ _ _)
  have h₂ (j) : ∑ i, hM.realCoefficient f i * hM.realCoefficient (v j) i = c j := by
    simp only [IsHermitian.realCoefficient, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun U _ ↦ ?_
    simp only [← mul_assoc, ← sum_mul]
    exact congrArg (· * v j U) (hM.eq_sum_realCoefficient f U).symm
  calc
    _ = ∑ i, ∑ j, F (e j) * c j *
        (hM.realCoefficient f i * hM.realCoefficient (v j) i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sq]
      conv_lhs => rhs; rhs; rw [h₁ i]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hz : hM.realCoefficient (v j) i = 0
      · simp [hz]
      rw [coeff_eigenvalue hM (he j) i hz]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sum, h₂, sq, mul_assoc]

end RealSums

variable {L : ℕ} [NeZero L] {a b : ℝ} {m : ℕ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The functions `v_1, …, v_m` are an orthonormal basis of the functions that are even under the
flip of all spins, and `M v_j = e_j v_j`. -/
structure IsEvenResolution (a b : ℝ) (v : Fin m → 𝕌 → ℝ) (e : Fin m → ℝ) : Prop where
  /-- The functions are orthonormal. -/
  orthogonal : ∀ j k, ∑ U, v j U * v k U = if j = k then 1 else 0
  /-- Each function is invariant under the flip of all spins. -/
  even : ∀ j U, v j (flipAll U) = v j U
  /-- Each function is an eigenvector of `M` with the eigenvalue `e j`. -/
  eigen : ∀ j, periodicMatrix L a b *ᵥ v j = e j • v j
  /-- Every even function is the sum of its projections to the `v j`. -/
  expand : ∀ f : 𝕌 → ℝ, (∀ U, f (flipAll U) = f U) →
    ∀ U, ∑ j, (∑ W, f W * v j W) * v j U = f U

/-- For all real `a` and `b` there is an orthonormal eigenbasis of `M` on the functions that are
even under the flip of all spins. -/
theorem exists_even_resolution (a b : ℝ) :
    ∃ (m : ℕ) (v : Fin m → 𝕌 → ℝ) (e : Fin m → ℝ), IsEvenResolution a b v e := by
  let V : Submodule ℝ (EuclideanSpace ℝ (𝕌)) :=
    { carrier := {y | ∀ U, y (flipAll U) = y U}
      add_mem' := fun {y z} hy hz U ↦ by
        change ∀ U, y (flipAll U) = y U at hy
        change ∀ U, z (flipAll U) = z U at hz
        simp [hy, hz]
      zero_mem' := by simp
      smul_mem' := fun c y hy U ↦ by
        change ∀ U, y (flipAll U) = y U at hy
        simp [hy] }
  let M := periodicMatrix L a b
  have hM : M.IsHermitian := isHermitian_twistedMatrix _ _ _
  have hV : ∀ y ∈ V, toEuclideanLin M y ∈ V := by
    intro y hy U
    change (M *ᵥ y.ofLp) (flipAll U) = (M *ᵥ y.ofLp) U
    change ∀ U, y (flipAll U) = y U at hy
    rw [← mulVec_flipAll, funext hy]
  have hR := (isSymmetric_toEuclideanLin_iff.mpr hM).restrict_invariant hV
  let n := Module.finrank ℝ V
  let w : OrthonormalBasis (Fin n) ℝ V := hR.eigenvectorBasis rfl
  let e : Fin n → ℝ := hR.eigenvalues rfl
  let v (i : Fin n) := (w i).val.ofLp
  refine ⟨n, v, e, ?_, fun i ↦ (w i).property, ?_, ?_⟩
  · intro j k
    have h : ⟪(w j).val, (w k).val⟫_ℝ = if j = k then 1 else 0 := w.inner_eq_ite j k
    simpa only [PiLp.inner_apply, Real.inner_apply] using h
  · intro j
    exact congrArg (fun y : V ↦ y.val.ofLp) (hR.apply_eigenvectorBasis rfl j)
  intro f hf U
  let y : V := ⟨WithLp.toLp 2 f, hf⟩
  let ev : V →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ U).comp V.subtype
  have h := congrArg ev (w.sum_repr y)
  simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, smul_eq_mul] at h
  refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) h
  have hi : ⟪w j, y⟫_ℝ = ∑ W, f W * v j W := by
    rw [real_inner_comm]
    change ⟪y.val, (w j).val⟫_ℝ = _
    simp only [PiLp.inner_apply, Real.inner_apply]
    rfl
  rw [hi]
  rfl

end LGT.Ising.Boundary
