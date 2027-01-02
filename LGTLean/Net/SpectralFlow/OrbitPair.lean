/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Amplification

/-!
# Combining two families of symmetries in separated regions

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. `HasOrbitBound x W S a` means that there is a
finite family of `n` unitaries `U i`, supported in `S` and mapping the subspace `W` into itself,
with `∑ j, |⟨U i x, U j x⟩| ≤ n a` for every `i`. It implies `|⟨x, y⟩| ^ 2 ≤ dim W · a` for every
unit vector `y ∈ W`.

If `x` has such families in the disjoint regions `R` and `S`, with the bounds `a` and `b`, and its
connected correlations between `R` and `S` are at most `δ`, then the products of their members form
a family in `R ∪ S` with the bound `a b + δ`. Repeated use with pairs of equal size squares the
bound in every step, while the correlation error only has to be small at the scale of that step.

## Main results

* `ManyBody.SpectralFlow.HasOrbitBound.overlap`: the bound on the overlap.
* `ManyBody.SpectralFlow.HasOrbitBound.of_unitary`: a single unitary gives a family of two.
* `ManyBody.SpectralFlow.HasOrbitBound.pair`: the product of two families.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow.HasOrbitBound

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {x y : EuclideanSpace ℂ (Config X)} {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {R S : Finset V} {a b δ c : ℝ}

/-- If `x` has a family of symmetries of `W` with the bound `a`, then `|⟨x, y⟩| ^ 2 ≤ dim W · a` for
every unit vector `y ∈ W`. -/
theorem overlap (h : HasOrbitBound x W S a) (hy : y ∈ W) (hy' : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ Module.finrank ℂ W * a := by
  obtain ⟨ι, f, n, U, hu, hw, _, hg⟩ := h
  exact overlap_le_of_gram hu hw hg hy hy'

/-- Let `x` be a unit vector and `U` a unitary supported in `S` that maps `W` into itself, with
`1 + |⟨x, U x⟩| ≤ 2 a`. Then the family `{1, U}` has the bound `a`. -/
theorem of_unitary {U : Matrix (Config X) (Config X) ℂ} (hx : ‖x‖ = 1)
    (hU : U ∈ unitary _) (hw : W ≤ W.comap (toEuclideanLin U))
    (hs : U ∈ supportedOperators X S) (ha : 1 + ‖expect x U‖ ≤ 2 * a) :
    HasOrbitBound x W S a := by
  have he (v : EuclideanSpace ℂ (Config X)) : toEuclideanLin 1 v = v := by
    apply WithLp.ofLp_injective 2
    exact one_mulVec _
  let A (i : Bool) := if i then U else 1
  refine ⟨Bool, inferInstance, inferInstance, A, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact one_mem _
    exact hU
  · rintro (_ | _)
    · exact fun v hv ↦ Submodule.mem_comap.2 (by simpa [A, he])
    exact hw
  · rintro (_ | _)
    · exact one_mem _
    exact hs
  · rintro (_ | _)
    · simpa [A, inner_self_eq_norm_sq_to_K, hx, expect, add_comm] using ha
    · have hb : 1 + ‖⟪toEuclideanLin U x, x⟫_ℂ‖ ≤ 2 * a := by
        rw [norm_inner_symm]
        exact ha
      simpa [A, inner_self_eq_norm_sq_to_K, hx, norm_toEuclideanLin_of_unitary hU] using hb

private theorem inner_le {A B C D : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ unitary _) (hB : B ∈ unitary _) (hC : C ∈ unitary _) (hD : D ∈ unitary _)
    (hsA : A ∈ supportedOperators X R) (hsB : B ∈ supportedOperators X R)
    (hsC : C ∈ supportedOperators X S) (hsD : D ∈ supportedOperators X S)
    (hdis : Disjoint R S) (hc : CorrelationBound x R S δ) :
    ‖⟪toEuclideanLin (A * C) x, toEuclideanLin (B * D) x⟫_ℂ‖ ≤
      ‖⟪toEuclideanLin A x, toEuclideanLin B x⟫_ℂ‖ *
      ‖⟪toEuclideanLin C x, toEuclideanLin D x⟫_ℂ‖ + δ := by
  have hR : star A * B ∈ supportedOperators X R := mul_mem (star_mem hsA) hsB
  have hS : star C * D ∈ supportedOperators X S := mul_mem (star_mem hsC) hsD
  have he : star (A * C) * (B * D) = star A * B * (star C * D) := by
    rw [star_mul, ← mul_assoc, mul_assoc (star C),
      (commute_of_mem_supportedOperators_of_disjoint hR (star_mem hsC) hdis).eq.symm,
      mul_assoc]
  have h := hc _ hR _ hS
    (CStarRing.norm_le_one_of_mem_unitary (mul_mem (Unitary.star_mem hA) hB))
    (CStarRing.norm_le_one_of_mem_unitary (mul_mem (Unitary.star_mem hC) hD))
  rw [← expect_star_mul, ← expect_star_mul, ← expect_star_mul, he, ← norm_mul]
  exact sub_le_iff_le_add'.1 ((norm_sub_norm_le ..).trans h)

/-- **The product of two families.** Let `x` have families with the bounds `a` and `b` in disjoint
regions `R` and `S`, and connected correlations at most `δ` between `R` and `S`. Then it has a
family in `R ∪ S` with every bound `c ≥ a b + δ`. -/
theorem pair (hR : HasOrbitBound x W R a) (hS : HasOrbitBound x W S b)
    (hdis : Disjoint R S) (hc : CorrelationBound x R S δ) (hle : a * b + δ ≤ c) :
    HasOrbitBound x W (R ∪ S) c := by
  obtain ⟨ι, fi, ni, U, u, w, s, g⟩ := hR
  obtain ⟨κ, fj, nj, T, u', w', s', g'⟩ := hS
  refine ⟨ι × κ, inferInstance, inferInstance, fun i ↦ U i.1 * T i.2,
    fun i ↦ mul_mem (u _) (u' _), ?_, fun i ↦ mul_mem
      (supportedOperators_mono subset_union_left (s _))
      (supportedOperators_mono subset_union_right (s' _)), ?_⟩
  · intro i v hv
    apply Submodule.mem_comap.2
    rw [toEuclideanLin_mul_apply]
    exact w _ (w' _ hv)
  rintro ⟨i, j⟩
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun i' _ ↦ sum_le_sum (fun j' _ ↦
    inner_le (u i) (u i') (u' j) (u' j') (s i) (s i') (s' j) (s' j') hdis hc))).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  have h1 := mul_le_mul (g i) (g' j) (sum_nonneg fun _ _ ↦ norm_nonneg _)
    (le_trans (sum_nonneg fun _ _ ↦ norm_nonneg _) (g i))
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity :
    0 ≤ (Fintype.card ι : ℝ) * Fintype.card κ)
  linarith only [h1, h2]

end ManyBody.SpectralFlow.HasOrbitBound

end
