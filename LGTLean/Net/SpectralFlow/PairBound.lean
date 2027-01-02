/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Localization

/-!
# Omitting a region after inverse transport, with an error summed over pairs

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. For Hermitian matrices `H t`, a direction `F`, a
filter index `p` and a bandwidth `s`, `IsTransport p s H F U` says that the unitary `U` is a limit,
along uniform subdivisions of `[0, 1]` with mesh tending to zero, of the ordered products of the
exponentials `exp (i δ K_t)`. Here `K_t = generator p s (H t) F` is the filtered generator of the
spectral flow. Assume that `H t` for `0 ≤ t < 1` and `F` are sums of terms of range one and norm at
most `M`, one for each site (`HasTerms`), and let `p ≥ 1`, `s > 0`. Distances are those of a
`Geometry V D m`: a ball of radius `r` has at most `D (1 + r) ^ m` points.

Let `O` be supported in `S` and let `Z` be a region. Let `E_Z` be the conditional expectation onto
the operators supported outside `Z`, the normalized partial trace over the sites of `Z`
(`regionExpectation Zᶜ`). We prove

    ‖U* O U - E_Z (U* O U)‖
      ≤ 2 e^{2 J} ‖O‖ ∑ y ∈ Z, ∑ x ∈ S, exp (-(κ / p) (dist y x) ^ (p / (p + 1))),

with `J = generatorStrength s D m M` and `κ = rateBase s D m M`. Keeping the sum over pairs, instead
of the largest term times the number of sites, allows averaging over the position of `Z`.

## Main definitions

* `ManyBody.SpectralFlow.Geometry.distanceTo`: the distance to a nonempty finite set.

## Main results

* `ManyBody.SpectralFlow.IsTransport.norm_sub_le_pairs`: the bound above.
-/

open Matrix Finset SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] {D : ℝ} {m : ℕ} {S Z : Finset V} {g : Geometry V D m}

/-- The distance from `x` to the nonempty finite set `S`, the minimum of `dist x y` over `y ∈ S`. -/
def Geometry.distanceTo (g : Geometry V D m) (hS : S.Nonempty) (x : V) : ℕ :=
  S.inf' hS (g.dist x)

theorem Geometry.distanceTo_eq_zero (g : Geometry V D m) (hS : S.Nonempty) {x : V} (hx : x ∈ S) :
    g.distanceTo hS x = 0 :=
  Nat.eq_zero_of_le_zero ((inf'_le (g.dist x) hx).trans_eq (g.refl x))

/-- The distance to a nonempty set is a distance coordinate, that is, 1-Lipschitz. -/
theorem Geometry.isDistance_distanceTo (g : Geometry V D m) (hS : S.Nonempty) :
    g.IsDistance (g.distanceTo hS) := by
  intro x y
  obtain ⟨z, hz, he⟩ := exists_mem_eq_inf' hS (g.dist y)
  unfold distanceTo
  rw [he]
  exact (inf'_le (g.dist x) hz).trans (g.triangle x y z)

/-- The weight of the distance to `S` is at most the sum over `y ∈ S` of the weights of the
distances to `y`. -/
theorem Geometry.weight_distanceTo_le (g : Geometry V D m) (hS : S.Nonempty) (a α : ℝ)
    (x : V) : weight (g.distanceTo hS) a α x ≤ ∑ y ∈ S, weight (g.dist x) a α y := by
  obtain ⟨y, hy, he⟩ := exists_mem_eq_inf' hS (g.dist x)
  unfold weight distanceTo
  rw [he]
  exact single_le_sum (f := weight (g.dist x) a α) (fun _ _ ↦ weight_nonneg ..) hy

variable [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p : ℕ} {s M : ℝ}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U O : Matrix (Config X) (Config X) ℂ}

/-- An operator supported in the empty region is a multiple of the identity. -/
theorem scalar_of_empty_support (hO : O ∈ supportedOperators X ∅) [Nonempty (Config X)] :
    ∃ z : ℂ, O = z • (1 : Matrix (Config X) (Config X) ℂ) := by
  obtain ⟨x⟩ := ‹Nonempty (Config X)›
  obtain ⟨h1, h2⟩ := mem_supportedOperators_iff.1 hO
  refine ⟨O x x, ?_⟩
  ext y z
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hy : y = z
  · subst z
    rw [ite_eq_left rfl, mul_one]
    exact h2 y y x x (by simp) (by simp) (by simp) (by simp)
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
    rw [ite_eq_right hy, mul_zero]
    exact h1 _ _ ⟨v, notMem_empty _, hv⟩

/-- Let `U` be a transport along Hermitian `H t` in the direction `F`, where `F` and the `H t`,
`0 ≤ t < 1`, are sums of terms of range one and norm at most `M`, `p ≥ 1`, `s > 0`, and let `O` be
supported in `S`. The normalized partial trace over `Z` changes `U* O U` in norm by at most
`2 e^{2 J} ‖O‖ ∑ y ∈ Z, ∑ x ∈ S, exp (-(κ / p) (dist y x) ^ (p / (p + 1)))`, where
`J = generatorStrength s D m M` and `κ = rateBase s D m M`. -/
theorem IsTransport.norm_sub_le_pairs [Nonempty (Config X)] (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (hO : O ∈ supportedOperators X S) (Z : Finset V) :
    ‖star U * O * U - regionExpectation Zᶜ (star U * O * U)‖ ≤
      Real.exp (2 * generatorStrength s D m M) * (2 * ‖O‖) *
        ∑ y ∈ Z, ∑ x ∈ S, weight (g.dist y) (rate p s D m M) (kernelExponent p) x := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain ⟨z, rfl⟩ := scalar_of_empty_support hO
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Unitary.star_mul_self_of_mem hU.1,
      regionExpectation_smul, regionExpectation_one]
    simp
  have h1 := hU.hasTail_of_local hp hs hD hM hH hT hF (g.isDistance_distanceTo hS)
    (fun _ hx ↦ g.distanceTo_eq_zero hS hx) (mem_matrixNet_region.2 hO)
  exact (h1.norm_sub_expectation_le (by positivity) (weight_nonneg _ _ _) Z).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ g.weight_distanceTo_le hS _ _ y)
      (by positivity))

end ManyBody.SpectralFlow

end
