/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.SpectralFlow.Correctability
import QICLean.Channel.KrausMap.KrausAction
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Coherent decoding from a region

The rows `D i` of an isometry are operators on the physical system. Their index `i`
is the recovered register. The error is a Hilbert space norm on the joint output,
with a common residual state for every input. This definition gives the same error
bound with an arbitrary reference system, even after an arbitrary channel supported
on the erased sites. We retain the channel's environment in the estimate.

This belongs with quantum channels on finite systems in QICLean once its interface settles.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι κ τ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ] [Fintype τ]
  {D : ι → Matrix n n ℂ} {w : ι → EuclideanSpace ℂ n} {z : EuclideanSpace ℂ n} {ε ε' : ℝ}

/-- Stack an operator family into a map with a distinguished output register. -/
def readout (D : ι → Matrix n n ℂ) : Matrix (ι × n) n ℂ :=
  Matrix.of fun i j ↦ D i.1 i.2 j

theorem readout_isometry (h : Kraus.IsTP D) : (readout D)ᴴ * readout D = 1 := by
  unfold Kraus.IsTP at h
  rw [← h]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact sum_congr rfl fun k _ ↦ rfl

theorem sum_norm_sq_of_isTP (h : Kraus.IsTP D) (x : EuclideanSpace ℂ n) :
    ∑ i, ‖toEuclideanLin (D i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : ∑ i, star (D i) * D i = 1 := h
  have h2 (y : EuclideanSpace ℂ n) : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact Complex.ofReal_re _
  have h3 : toEuclideanLin 1 x = x := WithLp.ofLp_injective 2 (one_mulVec _)
  conv_rhs => rw [← h2]
  have he : ⟪x, x⟫_ℂ = ∑ i, ⟪toEuclideanLin (D i) x, toEuclideanLin (D i) x⟫_ℂ := by
    calc
      _ = ⟪x, toEuclideanLin (∑ i, star (D i) * D i) x⟫_ℂ := by rw [h1, h3]
      _ = _ := by
        rw [map_sum, LinearMap.sum_apply, inner_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [toEuclideanLin_mul_apply, star_eq_conjTranspose,
          toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [he, Complex.re_sum]
  exact sum_congr rfl fun _ _ ↦ (h2 _).symm

/-- A coherent decoder of an orthonormal family. The squared error is uniform on
all superpositions, with common unit residual vector `z`. -/
structure Decodes (w : ι → EuclideanSpace ℂ n) (D : ι → Matrix n n ℂ)
    (z : EuclideanSpace ℂ n) (ε : ℝ) : Prop where
  orthonormal : Orthonormal ℂ w
  unit : ‖z‖ = 1
  complete : Kraus.IsTP D
  error : ∀ c : ι → ℂ, ∑ i, ‖toEuclideanLin (D i) (∑ j, c j • w j) - c i • z‖ ^ 2 ≤
    ε ^ 2 * ∑ j, ‖c j‖ ^ 2

theorem Decodes.mono (h : Decodes w D z ε) (hε : 0 ≤ ε) (hle : ε ≤ ε') :
    Decodes w D z ε' :=
  ⟨h.orthonormal, h.unit, h.complete, fun c ↦ (h.error c).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε hle _) (by positivity))⟩

/-- An exact readout after a nearby map works after the actual transport. The
operator norm controls the whole output, without a factor for the logical dimension. -/
theorem Decodes.of_approx [DecidableEq ι] {U Y : Matrix n n ℂ}
    (hw : Orthonormal ℂ w) (hz : ‖z‖ = 1) (hD : Kraus.IsTP D)
    (hU : U ∈ unitary (Matrix n n ℂ)) (he : ‖U - Y‖ ≤ ε)
    (hd : ∀ i j, toEuclideanLin (D i) (toEuclideanLin Y (w j)) = if i = j then z else 0) :
    Decodes (toEuclideanLin U ∘ w) D z ε := by
  refine ⟨?_, hz, hD, fun c ↦ ?_⟩
  · rw [orthonormal_iff_ite] at hw ⊢
    exact fun i j ↦ (inner_unitary hU _ _).trans (hw i j)
  let v := ∑ j, c j • w j
  have h1 (i) : toEuclideanLin (D i) (toEuclideanLin Y v) = c i • z := by
    simp [v, map_sum, hd, smul_ite]
  have h2 (i) : toEuclideanLin (D i) (∑ j, c j • (toEuclideanLin U ∘ w) j) - c i • z =
      toEuclideanLin (D i) (toEuclideanLin (U - Y) v) := by
    rw [← h1, map_sub, LinearMap.sub_apply, map_sub]
    simp only [v, map_sum, map_smul, Function.comp_apply]
  simp only [h2, sum_norm_sq_of_isTP hD]
  have h3 := (Matrix.norm_toEuclideanLin_apply_le (U - Y) v).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq ?_
  rw [mul_pow, LGT.IsGappedVacua.norm_sq_sum_smul hw]

/-- **The same decoder works after any commuting channel, with any reference.**
The squared norm is written in components of the reference `t`, the output register
`i` and the environment `a`. In particular the residual state depends only on the
noise, and has norm one. -/
theorem Decodes.with_noise (h : Decodes w D z ε) {F : κ → Matrix n n ℂ} (hf : Kraus.IsTP F)
    (hc : ∀ i a, Commute (D i) (F a)) (c : τ → ι → ℂ) :
    (∑ a, ‖toEuclideanLin (F a) z‖ ^ 2 = 1) ∧
    ∑ t, ∑ i, ∑ a, ‖toEuclideanLin (D i) (toEuclideanLin (F a) (∑ j, c t j • w j)) -
      c t i • toEuclideanLin (F a) z‖ ^ 2 ≤ ε ^ 2 * ∑ t, ∑ j, ‖c t j‖ ^ 2 := by
  refine ⟨by rw [sum_norm_sq_of_isTP hf, h.unit, one_pow], ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun t _ ↦ le_trans (le_of_eq ?_) (h.error (c t))
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_norm_sq_of_isTP hf]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← toEuclideanLin_mul_apply, (hc i a).eq, map_sub, map_smul,
    toEuclideanLin_mul_apply]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {S K : Finset V}

/-- The decoding isometry is built from operators on `K`. Only the choice of logical
basis, residual state and isometry is existential. -/
def HasDecoder (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (ι : Type*) [Fintype ι] (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (K : Finset V)
    (ε : ℝ) : Prop :=
  ∃ (w : ι → EuclideanSpace ℂ (Config X)) (D : ι → Matrix (Config X) (Config X) ℂ)
    (z : EuclideanSpace ℂ (Config X)), Submodule.span ℂ (Set.range w) = W ∧
    (∀ i, D i ∈ supportedOperators X K) ∧ Decodes w D z ε

theorem HasDecoder.mono (h : HasDecoder X ι W K ε) (hKS : K ⊆ S)
    (hε : 0 ≤ ε) (hle : ε ≤ ε') : HasDecoder X ι W S ε' := by
  obtain ⟨w, D, z, hw, hd, h⟩ := h
  exact ⟨w, D, z, hw, fun i ↦ supportedOperators_mono hKS (hd i), h.mono hε hle⟩

end ManyBody.SpectralFlow

end
