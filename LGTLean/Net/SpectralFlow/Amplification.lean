/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Overlap
import LGTLean.Net.SpectralFlow.Uncertainty

/-!
# Amplifying a symmetry obstruction to state preparation

Take disjoint regions supporting unitaries that preserve a target subspace. Suppose
a test state has small absolute expectation of each unitary and its correlations between
any one region and the others are small. Appending a unitary doubles an orbit and reduces
its average Gram row sum by a fixed factor, up to the correlation error. Iterating gives
exponential decay in the number of regions, down to a multiple of that error.

This belongs with the matrix subspace tools in QICLean once their interface settles.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- Connected correlation bound on contractions in two regions. -/
def CorrelationBound (x : EuclideanSpace ℂ (Config X)) (R S : Finset V) (δ : ℝ) : Prop :=
  ∀ A ∈ supportedOperators X R, ∀ B ∈ supportedOperators X S, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ‖expect x (A * B) - expect x A * expect x B‖ ≤ δ

/-- An orbit of unitaries supported in a region, preserving the subspace, with the
absolute Gram row sum divided by the orbit size bounded by `r`. -/
def HasOrbitBound (x : EuclideanSpace ℂ (Config X))
    (W : Submodule ℂ (EuclideanSpace ℂ (Config X))) (S : Finset V) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (U : ι → Matrix (Config X) (Config X) ℂ),
    (∀ i, U i ∈ unitary (Matrix (Config X) (Config X) ℂ)) ∧
    (∀ i, W ≤ W.comap (toEuclideanLin (U i))) ∧ (∀ i, U i ∈ supportedOperators X S) ∧
    ∀ i, ∑ j, ‖⟪toEuclideanLin (U i) x, toEuclideanLin (U j) x⟫_ℂ‖ ≤ Fintype.card ι * r

variable {x y : EuclideanSpace ℂ (Config X)} {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {R S : Finset V} {r δ ρ C : ℝ} {A : Matrix (Config X) (Config X) ℂ}

private theorem HasOrbitBound.one (hx : ‖x‖ = 1) (hr : 1 ≤ r) :
    HasOrbitBound x W ∅ r := by
  have he (y : EuclideanSpace ℂ (Config X)) : toEuclideanLin 1 y = y := by
    apply WithLp.ofLp_injective 2
    exact one_mulVec _
  refine ⟨Unit, inferInstance, inferInstance, fun _ ↦ 1, fun _ ↦ one_mem _, ?_,
    fun _ ↦ one_mem _, ?_⟩
  · intro _ z hz
    exact Submodule.mem_comap.2 (by rwa [he])
  · intro _
    simpa [he, inner_self_eq_norm_sq_to_K, hx] using hr

private theorem HasOrbitBound.step (hr : HasOrbitBound x W S r)
    (hA : A ∈ unitary (Matrix (Config X) (Config X) ℂ)) (hW : W ≤ W.comap (toEuclideanLin A))
    (hR : A ∈ supportedOperators X R) (hdis : Disjoint R S)
    (he : ‖expect x A‖ ≤ ρ) (hc : CorrelationBound x R S δ)
    {r' : ℝ} (hle : (1 + ρ) * r + δ ≤ 2 * r') :
    HasOrbitBound x W (R ∪ S) r' := by
  obtain ⟨ι, f, n, U, hu, hw, hs, h⟩ := hr
  let v (i : ι) := toEuclideanLin (U i) x
  let m (i j : ι) := ‖⟪v i, v j⟫_ℂ‖
  have hρ := le_trans (norm_nonneg _) he
  have hcross (i j : ι) :
      ‖⟪v i, toEuclideanLin A (v j)⟫_ℂ‖ ≤ ρ * m i j + δ := by
    have h1 := hc A hR (star (U i) * U j) (mul_mem (star_mem (hs i)) (hs j))
      (CStarRing.norm_le_one_of_mem_unitary hA)
      (CStarRing.norm_le_one_of_mem_unitary (mul_mem (Unitary.star_mem (hu i)) (hu j)))
    have h2 := commute_of_mem_supportedOperators_of_disjoint hR (star_mem (hs i)) hdis
    rw [← mul_assoc, h2.eq, mul_assoc, expect_star_mul, expect_star_mul,
      toEuclideanLin_mul_apply] at h1
    have h3 := (norm_sub_norm_le ..).trans h1
    rw [norm_mul] at h3
    exact (sub_le_iff_le_add'.mp h3).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right he (norm_nonneg _)) _)
  let T (i : Bool × ι) := if i.1 then A * U i.2 else U i.2
  refine ⟨Bool × ι, inferInstance, inferInstance, T, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    · exact hu i
    · exact mul_mem hA (hu i)
  · rintro ⟨_ | _, i⟩ z hz
    · exact hw i hz
    · change toEuclideanLin (A * U i) z ∈ W
      rw [toEuclideanLin_mul_apply]
      exact hW (hw i hz)
  · have hS (i) := supportedOperators_mono (subset_union_right (s₁ := R)) (hs i)
    rintro ⟨_ | _, i⟩
    · exact hS i
    · exact mul_mem (supportedOperators_mono subset_union_left hR) (hS i)
  · rintro ⟨b, i⟩
    rw [Fintype.sum_prod_type_right]
    have hrow (j) : ∑ d : Bool, ‖⟪toEuclideanLin (T (b, i)) x, toEuclideanLin (T (d, j)) x⟫_ℂ‖ ≤
        (1 + ρ) * m i j + δ := by
      rw [Fintype.sum_bool]
      cases b
      · change ‖⟪v i, toEuclideanLin (A * U j) x⟫_ℂ‖ + m i j ≤ _
        rw [toEuclideanLin_mul_apply]
        change ‖⟪v i, toEuclideanLin A (v j)⟫_ℂ‖ + m i j ≤ _
        linarith [hcross i j]
      · simp only [T, ite_true, Bool.false_eq_true, ite_false, toEuclideanLin_mul_apply,
          inner_unitary hA]
        change m i j + ‖⟪toEuclideanLin A (v i), v j⟫_ℂ‖ ≤ _
        rw [norm_inner_symm (toEuclideanLin A (v i))]
        have hsym : m i j = m j i := norm_inner_symm _ _
        rw [hsym]
        linarith [hcross j i]
    refine (sum_le_sum (fun j _ ↦ hrow j)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ 1 + ρ)
    refine (add_le_add_left hm _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- **Exponential amplification with a correlation floor.** The correlation assumption is
only used to separate a single region from the union of a subset of the remaining regions.
No factor of the number of regions multiplies the final correlation term. -/
theorem overlap_le_of_symmetries {ι : Type*} (T : Finset ι)
    (R : ι → Finset V) (U : ι → Matrix (Config X) (Config X) ℂ)
    (hu : ∀ i ∈ T, U i ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (hw : ∀ i ∈ T, W ≤ W.comap (toEuclideanLin (U i)))
    (hs : ∀ i ∈ T, U i ∈ supportedOperators X (R i))
    (he : ∀ i ∈ T, ‖expect x (U i)‖ ≤ ρ)
    (hc : ∀ i ∈ T, ∀ S ⊆ T, i ∉ S → Disjoint (R i) (S.biUnion R) ∧
      CorrelationBound x (R i) (S.biUnion R) δ)
    (hC : 0 ≤ C) (hδ : δ ≤ (1 - ρ) * C) (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * (((1 + ρ) / 2) ^ T.card + C) := by
  classical
  suffices HasOrbitBound x W (T.biUnion R) (((1 + ρ) / 2) ^ T.card + C) by
    obtain ⟨ι', f, n, U', hu', hw', _, h⟩ := this
    exact overlap_le_of_gram hu' hw' h hy hy'
  induction T using Finset.induction_on with
  | empty =>
    rw [biUnion_empty, card_empty, pow_zero]
    exact .one hx (le_add_of_nonneg_right hC)
  | @insert i T hi ih =>
    have hsub := subset_insert i T
    have h1 := ih (fun j hj ↦ hu j (hsub hj)) (fun j hj ↦ hw j (hsub hj))
      (fun j hj ↦ hs j (hsub hj)) (fun j hj ↦ he j (hsub hj))
      (fun j hj S hS ↦ hc j (hsub hj) S (hS.trans hsub))
    have h2 := hc i (mem_insert_self ..) T hsub hi
    rw [biUnion_insert, card_insert_of_notMem hi, pow_succ]
    refine h1.step (hu i (mem_insert_self ..)) (hw i (mem_insert_self ..))
      (hs i (mem_insert_self ..)) h2.1 (he i (mem_insert_self ..)) h2.2 ?_
    linarith

end ManyBody.SpectralFlow

end
