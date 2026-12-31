/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Locality
import LGTLean.Net.MatrixNet
import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Transport of correctable regions

For a subspace `W`, scalar compression of every operator on a region is the exact erasure
criterion. Test it at the start of a spectral flow. At the end we obtain a bound on the scalar
compression error in operator norm on every smaller region, paying only for the sites removed
by the conditional expectation. Neither the code dimension nor the dimension of a site appears
in the loss.

This belongs with the matrix net and spectral flow in QICLean once their interface settles.
-/

open Finset Matrix SpectralFilter LGT
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n : Type*} [Fintype n] [DecidableEq n] {W : Submodule ℂ (EuclideanSpace ℂ n)}
  {O U Y : Matrix n n ℂ} {ε ε' : ℝ}

/-- Scalar compression in operator norm, tested on every pair of vectors of the subspace. -/
def ScalarCompression (W : Submodule ℂ (EuclideanSpace ℂ n)) (O : Matrix n n ℂ) (ε : ℝ) : Prop :=
  ∃ z : ℂ, ∀ x ∈ W, ∀ y ∈ W, ‖⟪x, toEuclideanLin O y⟫_ℂ - z * ⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖

theorem ScalarCompression.mono (h : ScalarCompression W O ε) (hle : ε ≤ ε') :
    ScalarCompression W O ε' := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun x hx y hy ↦ (hz x hx y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _))⟩

theorem ScalarCompression.of_span {ι : Type*} [Finite ι] {v : ι → EuclideanSpace ℂ n}
    {z : ℂ} (h : ∀ i j, ⟪v i, toEuclideanLin O (v j)⟫_ℂ = z * ⟪v i, v j⟫_ℂ) :
    ScalarCompression (Submodule.span ℂ (Set.range v)) O 0 := by
  let _ := Fintype.ofFinite ι
  refine ⟨z, fun x hx y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem inner_conjugate (U O : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, toEuclideanLin (star U * O * U) y⟫_ℂ =
      ⟪toEuclideanLin U x, toEuclideanLin O (toEuclideanLin U y)⟫_ℂ := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, star_eq_conjTranspose,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem inner_unitary (hU : U ∈ unitary (Matrix n n ℂ)) (x y : EuclideanSpace ℂ n) :
    ⟪toEuclideanLin U x, toEuclideanLin U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h1 : ∀ z : EuclideanSpace ℂ n, toEuclideanLin 1 z = z := fun z ↦ by
    apply WithLp.ofLp_injective 2
    exact one_mulVec _
  simpa only [h1, mul_one, Unitary.star_mul_self_of_mem hU] using
    (inner_conjugate U 1 x y).symm

theorem norm_unitary (hU : U ∈ unitary (Matrix n n ℂ)) (x : EuclideanSpace ℂ n) :
    ‖toEuclideanLin U x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_unitary hU, ← norm_eq_sqrt_re_inner]

theorem ScalarCompression.of_norm_sub_le (h : ScalarCompression W Y 0)
    (hle : ‖O - Y‖ ≤ ε) : ScalarCompression W O ε := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun x hx y hy ↦ ?_⟩
  have he : ⟪x, toEuclideanLin Y y⟫_ℂ = z * ⟪x, y⟫_ℂ := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hz x hx y hy
  have hsub : toEuclideanLin (O - Y) y =
      toEuclideanLin O y - toEuclideanLin Y y := by rw [map_sub]; rfl
  rw [← he, ← inner_sub_right, ← hsub]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm ε, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Entropy.norm_toEuclideanLin_le (O - Y) y).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) (norm_nonneg _)

/-- Pull a test back by a unitary and replace it by a nearby operator with scalar compression. -/
theorem ScalarCompression.map_unitary (h : ScalarCompression W Y 0)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hle : ‖star U * O * U - Y‖ ≤ ε) :
    ScalarCompression (W.map (toEuclideanLin U)) O ε := by
  obtain ⟨z, hz⟩ := h.of_norm_sub_le hle
  refine ⟨z, fun x hx y hy ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hy
  rw [← inner_conjugate U O a b, inner_unitary hU, norm_unitary hU, norm_unitary hU]
  exact hz a ha b hb

/-- The transported space equals the band if an orthonormal family of the correct size
is carried into the band. -/
theorem map_span_eq_of_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hU : U ∈ unitary (Matrix n n ℂ)) {v : ι → EuclideanSpace ℂ n} (hv : Orthonormal ℂ v)
    {w : κ → EuclideanSpace ℂ n} (hw : Orthonormal ℂ w) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hmap : ∀ i, toEuclideanLin U (v i) ∈ Submodule.span ℂ (Set.range w)) :
    (Submodule.span ℂ (Set.range v)).map (toEuclideanLin U) =
      Submodule.span ℂ (Set.range w) := by
  classical
  have h1 : Orthonormal ℂ (toEuclideanLin U ∘ v) := by
    rw [orthonormal_iff_ite] at hv ⊢
    intro i j
    rw [Function.comp_apply, Function.comp_apply, inner_unitary hU, hv]
  rw [Submodule.map_span, ← Set.range_comp]
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hmap i
  · rwa [finrank_span_eq_card hw.linearIndependent, finrank_span_eq_card h1.linearIndependent]

section Region

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {s D M d : ℝ} {g : Geometry V D m} {ρ : V → ℕ} {R Z : Finset V}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U O : Matrix (Config X) (Config X) ℂ}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}

/-- Dropping the sites in `Z` changes the observable by at most the sum of its tails there. -/
theorem HasTail.norm_sub_expectation_le {C : ℝ} {ω : V → ℝ}
    (h : HasTail (matrixNet X) ω C O) (hC : 0 ≤ C) (hω : ∀ x, 0 ≤ ω x)
    (Z : Finset V) :
    ‖O - regionExpectation Zᶜ O‖ ≤ C * ∑ x ∈ Z, ω x := by
  have h1 := norm_sub_regionExpectation_le Zᶜ O (fun x ↦ C * ω x) (fun x _ A hA hU ↦ ?_)
  · simpa only [compl_compl, mul_sum] using h1
  · have h2 := h {x} A hA
    rw [Ring.lie_def, norm_sub_rev, sum_singleton] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC (CStarRing.norm_le_one_of_mem_unitary hU)) (hω x))

/-- **Transport of a correctable region.** Exact scalar compression for operators off `Z`
at the start implies approximate scalar compression at distance `d` from `Z` at the end.
The cost is proportional to the size of `Z`, even when `R` is much larger. -/
theorem IsTransport.scalarCompression (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (hρ : g.IsDistance ρ)
    (hρR : ∀ x ∈ R, ρ x = 0) (hd : 0 ≤ d) (hρZ : ∀ x ∈ Z, d ≤ ρ x)
    (hW : ∀ Y ∈ supportedOperators X Zᶜ, ScalarCompression W Y 0)
    (hO : O ∈ supportedOperators X R) :
    ScalarCompression (W.map (toEuclideanLin U)) O
      (2 * Real.exp (2 * generatorStrength s D m M) * Z.card *
        Real.exp (-(rate p s D m M * d ^ kernelExponent p)) * ‖O‖) := by
  refine (hW _ (regionExpectation_mem_supportedOperators _
    (star U * O * U))).map_unitary hU.1 ?_
  have h1 := hU.hasTail_of_local hp hs hD hM hH hT hF hρ hρR (mem_matrixNet_region.2 hO)
  have h2 : ∑ x ∈ Z, weight ρ (rate p s D m M) (kernelExponent p) x ≤
      Z.card * Real.exp (-(rate p s D m M * d ^ kernelExponent p)) := by
    refine sum_le_of_card_le le_rfl (Real.exp_pos _).le fun x hx ↦ ?_
    rw [weight, neg_mul, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd (hρZ x hx)
      (kernelExponent_pos hp).le) (rate_pos hp hs D m hM).le
  exact (h1.norm_sub_expectation_le (by positivity) (weight_nonneg _ _ _) Z).trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

end Region

end ManyBody.SpectralFlow

end
