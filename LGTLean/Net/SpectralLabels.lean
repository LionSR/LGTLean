/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralSubspace
import QICLean.ManyBody.Hamiltonian.GroundSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral labels without sorting the eigenvalues

Given a diagonalizing unitary with known column labels, read an entire
energy eigenspace, with multiplicity, off the labels. Equal energies need
not be grouped or ordered. A single formula gives the trace of every
complex-time exponential.

These basis calculations are independent of gauge theory and belong in QICLean.
-/

open Finset Matrix LGT
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [DecidableEq I]
  {H U : Matrix I I ℂ} {E : I → ℝ} {e : ℝ}

/-- The columns of `U` are an orthonormal eigenbasis with real labels `E`. -/
structure SpectralLabels (H U : Matrix I I ℂ) (E : I → ℝ) : Prop where
  unitary : U ∈ unitaryGroup I ℂ
  eigen : H * U = U * diagonal (fun i ↦ (E i : ℂ))

namespace SpectralLabels

theorem reconstruct (h : SpectralLabels H U E) :
    H = U * diagonal (fun i ↦ (E i : ℂ)) * Uᴴ := by
  rw [← h.eigen, Matrix.mul_assoc, show U * Uᴴ = 1 from h.unitary.2, Matrix.mul_one]

theorem analysis (h : SpectralLabels H U E) :
    Uᴴ * H = diagonal (fun i ↦ (E i : ℂ)) * Uᴴ := by
  rw [h.reconstruct, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show Uᴴ * U = 1 from h.unitary.1,
    Matrix.one_mul]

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

theorem synthesize_iff (h : SpectralLabels H U E) (a : I → ℂ) :
    WithLp.toLp 2 (U *ᵥ a) ∈ groundSpace H e ↔ ∀ i, a i ≠ 0 → E i = e := by
  rw [h.mem_iff, WithLp.ofLp_toLp, mulVec_mulVec, show Uᴴ * U = 1 from h.unitary.1, one_mulVec]

theorem exists_label (h : SpectralLabels H U E) {x : EuclideanSpace ℂ I}
    (hx : x ∈ groundSpace H e) (hn : x ≠ 0) : ∃ i, E i = e := by
  by_contra! he
  have hz : Uᴴ *ᵥ x.ofLp = 0 :=
    funext fun i ↦ not_ne_iff.1 (mt ((h.mem_iff.1 hx) i) (he i))
  apply hn
  apply WithLp.ofLp_injective 2
  have h' := congrArg U.mulVec hz
  rwa [mulVec_mulVec, show U * Uᴴ = 1 from h.unitary.2, one_mulVec, mulVec_zero] at h'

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

/-- Analysis in just the coordinates with energies in a given set. -/
def restrict (H U : Matrix I I ℂ) (E : I → ℝ) (S : Set ℝ) :
    spectralSubspace (toEuclideanLin H) S →ₗ[ℂ] ({i // E i ∈ S} → ℂ) where
  toFun x i := (Uᴴ *ᵥ x.val.ofLp) i
  map_add' x y := by ext i; simp [mulVec_add]
  map_smul' a x := by ext i; simp [mulVec_smul]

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

theorem spectral_dimension (h : SpectralLabels H U E) (S : Set ℝ) :
    Module.finrank ℂ (spectralSubspace (toEuclideanLin H) S) = Nat.card {i // E i ∈ S} := by
  classical
  rw [(LinearEquiv.ofBijective _ (h.restrict_bijective S)).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

theorem multiplicity (h : SpectralLabels H U E) (e : ℝ) :
    Module.finrank ℂ (groundSpace H e) = Nat.card {i // E i = e} := by
  have he : spectralSubspace (toEuclideanLin H) {e} = groundSpace H e := by
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (eigenspace_le_spectralSubspace rfl)
    rw [Set.mem_singleton_iff.1 ht]
    exact le_rfl
  rw [← he, h.spectral_dimension]
  rfl

theorem exp (h : SpectralLabels H U E) (t : ℂ) :
    NormedSpace.exp (t • H) = U * diagonal (fun i ↦ Complex.exp (t * E i)) * Uᴴ := by
  let u : (Matrix I I ℂ)ˣ := ⟨U, Uᴴ, h.unitary.2, h.unitary.1⟩
  have he : t • H = u.val * diagonal (fun i ↦ t * (E i : ℂ)) * (↑u⁻¹ : Matrix I I ℂ) := by
    rw [h.reconstruct, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  rw [he, Matrix.exp_units_conj u, Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rfl

theorem trace_exp (h : SpectralLabels H U E) (t : ℂ) :
    (NormedSpace.exp (t • H)).trace = ∑ i, Complex.exp (t * E i) := by
  rw [h.exp, trace_mul_cycle, show Uᴴ * U = 1 from h.unitary.1, Matrix.one_mul, trace_diagonal]

end SpectralLabels

end ManyBody

end
