/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralSubspace
import QICLean.ManyBody.Hamiltonian.GroundSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral subspaces and exponentials from a diagonalization

Let `H` be a complex matrix, `U` a unitary matrix and `E : I → ℝ` with `H U = U diag(E)`, so that
the columns of `U` are an orthonormal basis of eigenvectors with the eigenvalues `E i`
(`ManyBody.SpectralLabels H U E`). The eigenvalues may be listed in any order and with repetitions.
A vector `x` lies in the span of the eigenvectors with eigenvalues in a set `S ⊆ ℝ`
(`LGT.spectralSubspace`) if and only if `(Uᴴ x) i = 0` for all `i` with `E i ∉ S`.

## Main results

* `ManyBody.SpectralLabels.mem_iff`, `ManyBody.SpectralLabels.spectral_iff`: the criterion, for one
  eigenvalue and for a set.
* `ManyBody.SpectralLabels.spectral_dimension`, `ManyBody.SpectralLabels.multiplicity`: the
  dimension is the number of the `i` with `E i ∈ S`, respectively `E i = e`.
* `ManyBody.SpectralLabels.exp`, `ManyBody.SpectralLabels.trace_exp`: `e^{t H} = U diag(e^{t E}) Uᴴ`
  and `tr e^{t H} = ∑ i, e^{t E i}` for complex `t`.
-/

open Finset Matrix LGT
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [DecidableEq I]
  {H U : Matrix I I ℂ} {E : I → ℝ} {e : ℝ}

/-- The columns of `U` are an orthonormal basis of eigenvectors of `H` with the real eigenvalues
`E i`. -/
structure SpectralLabels (H U : Matrix I I ℂ) (E : I → ℝ) : Prop where
  /-- `U` is unitary. -/
  unitary : U ∈ unitaryGroup I ℂ
  /-- `H U = U diag(E)`. -/
  eigen : H * U = U * diagonal (fun i ↦ (E i : ℂ))

namespace SpectralLabels

/-- `H = U diag(E) Uᴴ`. -/
theorem reconstruct (h : SpectralLabels H U E) :
    H = U * diagonal (fun i ↦ (E i : ℂ)) * Uᴴ := by
  rw [← h.eigen, Matrix.mul_assoc, show U * Uᴴ = 1 from h.unitary.2, Matrix.mul_one]

/-- `Uᴴ H = diag(E) Uᴴ`. -/
theorem analysis (h : SpectralLabels H U E) :
    Uᴴ * H = diagonal (fun i ↦ (E i : ℂ)) * Uᴴ := by
  rw [h.reconstruct, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show Uᴴ * U = 1 from h.unitary.1,
    Matrix.one_mul]

/-- `H x = e x` if and only if `E i = e` for every `i` with `(Uᴴ x) i ≠ 0`. -/
theorem mem_iff (h : SpectralLabels H U E) {x : EuclideanSpace ℂ I} :
    x ∈ groundSpace H e ↔ ∀ i, (Uᴴ *ᵥ x.ofLp) i ≠ 0 → E i = e := by
  rw [mem_groundSpace_iff_mulVec]
  have hi : Function.Injective (Uᴴ.mulVec) := by
    refine Function.LeftInverse.injective (g := U.mulVec) fun v ↦ ?_
    rw [mulVec_mulVec, show U * Uᴴ = 1 from h.unitary.2, one_mulVec]
  rw [← hi.eq_iff, mulVec_mulVec, h.analysis, ← mulVec_mulVec, mulVec_smul, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun he hi ↦ Complex.ofReal_injective (mul_right_cancel₀ hi he),
    fun he ↦ by
      by_cases hi : (Uᴴ *ᵥ x.ofLp) i = 0
      · rw [hi, mul_zero, mul_zero]
      · rw [he hi]⟩

/-- `U a` is an eigenvector of `H` with the eigenvalue `e`, or zero, if and only if `E i = e` for
every `i` with `a i ≠ 0`. -/
theorem synthesize_iff (h : SpectralLabels H U E) (a : I → ℂ) :
    WithLp.toLp 2 (U *ᵥ a) ∈ groundSpace H e ↔ ∀ i, a i ≠ 0 → E i = e := by
  rw [h.mem_iff, WithLp.ofLp_toLp, mulVec_mulVec, show Uᴴ * U = 1 from h.unitary.1, one_mulVec]

/-- Every eigenvalue `e` of `H` is one of the `E i`. -/
theorem exists_label (h : SpectralLabels H U E) {x : EuclideanSpace ℂ I}
    (hx : x ∈ groundSpace H e) (hn : x ≠ 0) : ∃ i, E i = e := by
  by_contra! he
  have hz : Uᴴ *ᵥ x.ofLp = 0 :=
    funext fun i ↦ not_ne_iff.1 (mt ((h.mem_iff.1 hx) i) (he i))
  apply hn
  apply WithLp.ofLp_injective 2
  have h' := congrArg U.mulVec hz
  rwa [mulVec_mulVec, show U * Uᴴ = 1 from h.unitary.2, one_mulVec, mulVec_zero] at h'

/-- `x` lies in the span of the eigenvectors with eigenvalues in `S` if and only if `E i ∈ S` for
every `i` with `(Uᴴ x) i ≠ 0`. -/
theorem spectral_iff (h : SpectralLabels H U E) (S : Set ℝ) {x : EuclideanSpace ℂ I} :
    x ∈ spectralSubspace (toEuclideanLin H) S ↔ ∀ i, (Uᴴ *ᵥ x.ofLp) i ≠ 0 → E i ∈ S := by
  constructor
  · intro hx i hi
    by_contra hn
    let f : EuclideanSpace ℂ I →ₗ[ℂ] ℂ :=
      (LinearMap.proj i).comp ((WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap.comp
        (toEuclideanLin Uᴴ))
    have hle : spectralSubspace (toEuclideanLin H) S ≤ LinearMap.ker f := by
      refine iSup₂_le fun e he y hy ↦ LinearMap.mem_ker.2 ?_
      exact not_ne_iff.1 fun hy' ↦ hn ((h.mem_iff.1 hy i hy').symm ▸ he)
    exact hi (LinearMap.mem_ker.1 (hle hx))
  · intro hx
    let a := Uᴴ *ᵥ x.ofLp
    have he : x = ∑ i, WithLp.toLp 2 (U *ᵥ Pi.single i (a i)) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_sum, ← Matrix.mulVec_sum, univ_sum_single]
      rw [show U *ᵥ a = x.ofLp from by
        rw [show a = Uᴴ *ᵥ x.ofLp from rfl, mulVec_mulVec, show U * Uᴴ = 1 from h.unitary.2,
          one_mulVec]]
    rw [he]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : a i = 0
    · simp [hi]
    refine eigenspace_le_spectralSubspace (hx i hi) ((h.synthesize_iff _).2 fun j hj ↦ ?_)
    by_contra hne
    exact hj (Pi.single_eq_of_ne (ne_of_apply_ne E hne) _)

/-- The linear map `x ↦ ((Uᴴ x) i)`, `E i ∈ S`, on the span of the eigenvectors with eigenvalues in
`S`. -/
def restrict (H U : Matrix I I ℂ) (E : I → ℝ) (S : Set ℝ) :
    spectralSubspace (toEuclideanLin H) S →ₗ[ℂ] ({i // E i ∈ S} → ℂ) where
  toFun x i := (Uᴴ *ᵥ x.val.ofLp) i
  map_add' x y := by ext i; simp [mulVec_add]
  map_smul' a x := by ext i; simp [mulVec_smul]

/-- The coordinates `(Uᴴ x) i` with `E i ∈ S` identify the span of the eigenvectors with eigenvalues
in `S` with the functions on `{i | E i ∈ S}`. -/
theorem restrict_bijective (h : SpectralLabels H U E) (S : Set ℝ) :
    Function.Bijective (restrict H U E S) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    by_contra hne
    have hn : x.val ≠ 0 := fun he ↦ hne (Subtype.ext he)
    have hz : Uᴴ *ᵥ x.val.ofLp = 0 := by
      funext i
      by_contra hi
      exact hi (congrFun hx ⟨i, (h.spectral_iff S).1 x.property i hi⟩)
    apply hn
    apply WithLp.ofLp_injective 2
    have h' := congrArg U.mulVec hz
    rwa [mulVec_mulVec, show U * Uᴴ = 1 from h.unitary.2, one_mulVec, mulVec_zero] at h'
  · intro a
    classical
    let b := fun i ↦ if hi : E i ∈ S then a ⟨i, hi⟩ else 0
    have hm : WithLp.toLp 2 (U *ᵥ b) ∈ spectralSubspace (toEuclideanLin H) S := by
      rw [h.spectral_iff, WithLp.ofLp_toLp, mulVec_mulVec, show Uᴴ * U = 1 from h.unitary.1,
        one_mulVec]
      exact fun i hi ↦ by_contra fun hne ↦ hi (dite_eq_right hne)
    refine ⟨⟨_, hm⟩, funext fun i ↦ ?_⟩
    change (Uᴴ *ᵥ (U *ᵥ b)) i = a i
    rw [mulVec_mulVec, show Uᴴ * U = 1 from h.unitary.1, one_mulVec]
    simp [b, i.property]

/-- The span of the eigenvectors with eigenvalues in `S` has the dimension `|{i | E i ∈ S}|`. -/
theorem spectral_dimension (h : SpectralLabels H U E) (S : Set ℝ) :
    Module.finrank ℂ (spectralSubspace (toEuclideanLin H) S) = Nat.card {i // E i ∈ S} := by
  classical
  rw [(LinearEquiv.ofBijective _ (h.restrict_bijective S)).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

/-- The multiplicity of the eigenvalue `e` of `H` is the number of the `i` with `E i = e`. -/
theorem multiplicity (h : SpectralLabels H U E) (e : ℝ) :
    Module.finrank ℂ (groundSpace H e) = Nat.card {i // E i = e} := by
  have he : spectralSubspace (toEuclideanLin H) {e} = groundSpace H e := by
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (eigenspace_le_spectralSubspace rfl)
    rw [Set.mem_singleton_iff.1 ht]
    exact le_rfl
  rw [← he, h.spectral_dimension]
  rfl

/-- `e^{t H} = U diag(e^{t E}) Uᴴ` for every complex number `t`. -/
theorem exp (h : SpectralLabels H U E) (t : ℂ) :
    NormedSpace.exp (t • H) = U * diagonal (fun i ↦ Complex.exp (t * E i)) * Uᴴ := by
  let u : (Matrix I I ℂ)ˣ := ⟨U, Uᴴ, h.unitary.2, h.unitary.1⟩
  have he : t • H = u.val * diagonal (fun i ↦ t * (E i : ℂ)) * (↑u⁻¹ : Matrix I I ℂ) := by
    rw [h.reconstruct, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  rw [he, Matrix.exp_units_conj u, Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rfl

/-- `tr e^{t H} = ∑ i, e^{t E i}` for every complex number `t`. -/
theorem trace_exp (h : SpectralLabels H U E) (t : ℂ) :
    (NormedSpace.exp (t • H)).trace = ∑ i, Complex.exp (t * E i) := by
  rw [h.exp, trace_mul_cycle, show Uᴴ * U = 1 from h.unitary.1, Matrix.one_mul, trace_diagonal]

end SpectralLabels

end ManyBody

end
