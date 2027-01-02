/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LocalPolar
import LGTLean.Net.SpectralFlow.Restriction

/-!
# Factorizing the spectral flow into two local unitaries

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. For Hermitian matrices `H t`, a direction `F`, a
filter index `p` and a bandwidth `s`, `IsTransport p s H F U` says that the unitary `U` is a limit,
along uniform subdivisions of `[0, 1]` with mesh tending to zero, of the ordered products of the
exponentials `exp (i δ K_t)`. Here `K_t = generator p s (H t) F` is the filtered generator of the
spectral flow. Assume that `H t` for `0 ≤ t < 1` and `F` are sums of terms of range one and norm at
most `M`, one for each site (`HasTerms`), and let `p ≥ 1`, `s > 0`. Distances are those of a
`Geometry V D m`: a ball of radius `r` has at most `D (1 + r) ^ m` points.

Let `S ⊆ V` and let `K` be a region such that every site outside `K` has distance at least `d` from
every site of `S`. Then there are unitaries `W` supported in `K` and `Y` supported in the complement
of `S` with, for `d ≥ 0`,

    ‖U - W Y‖ ≤ C |S| exp (-(κ / (2 p)) d ^ (p / (p + 1))),

where `C = factorizationCost p s D m M` and `κ = rateBase s D m M > 0`. Only the sites of `K`
outside `S` belong to both supports. The estimate is in operator norm on the whole Hilbert space.

For the proof let `W` be the restriction of the flow to `K` (`IsTransport.exists_restriction`). Then
`W* U` nearly commutes with every operator on a site of `S`, and hence is close to a unitary
supported outside `S` (`exists_local_unitary`).

## Main definitions

* `ManyBody.SpectralFlow.factorizationCost`: the constant `C`.

## Main results

* `ManyBody.SpectralFlow.IsTransport.factor_pairs`: the error as a sum over pairs of sites, for
  arbitrary `K` and `S`.
* `ManyBody.SpectralFlow.IsTransport.factor`: the bound in terms of the distance.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

/-- For unitaries `U`, `W`, `‖[W* U, O]‖ = ‖W O W* - U O U*‖`. -/
theorem norm_commutator_relative {A : Type*} [CStarAlgebra A]
    {U W : A} (hU : U ∈ unitary A) (hW : W ∈ unitary A) (O : A) :
    ‖star W * U * O - O * (star W * U)‖ = ‖W * O * star W - U * O * star U‖ := by
  have he : W * (star W * U * O - O * (star W * U)) * star U =
      U * O * star U - W * O * star W := by
    rw [mul_sub, sub_mul]
    simp only [mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]
    rw [← mul_assoc W (star W), Unitary.mul_star_self_of_mem hW, one_mul]
  rw [norm_sub_rev (W * _ * _), ← he, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hW]

/-- The constant in `IsTransport.factor`, independent of the number of sites and of the local
dimensions. -/
def factorizationCost (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) :=
  3 * generatorStrength s D m M * localizationCost p s D m M

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {p m : ℕ} {D s M d : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}

/-- **Factorization with an error summed over pairs.** Let `U` be a transport along Hermitian `H t`
in the direction `F`, where `F` and the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm
at most `M`, and let `p ≥ 1`, `s > 0`. For every region `K` there is a unitary `W` supported in `K`
such that for every `S` there is a unitary `Y` supported in the complement of `S` with
`‖U - W Y‖ ≤ 6 J e^{2 J} ∑ x ∈ S, ∑ y ∉ K, exp (-(κ / p) (dist x y) ^ (p / (p + 1)))`, where
`J = generatorStrength s D m M` and `κ = rateBase s D m M`. The unitary `W` does not depend on `S`.
-/
theorem IsTransport.factor_pairs (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (K : Finset V) :
    ∃ W ∈ supportedOperators X K, W ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
      ∀ S : Finset V, ∃ Y ∈ supportedOperators X Sᶜ, Y ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
        ‖U - W * Y‖ ≤ 6 * Real.exp (2 * generatorStrength s D m M) *
          generatorStrength s D m M *
          ∑ x ∈ S, ∑ y ∈ Kᶜ, weight (g.dist x) (rate p s D m M) (kernelExponent p) y := by
  obtain ⟨W, hw, hW, he⟩ := hU.exists_restriction hp hs hD hM hH hT hF K
  refine ⟨W, hw, hW, fun S ↦ ?_⟩
  let J := generatorStrength s D m M
  let ε (x : V) := Real.exp (2 * J) * (2 * 1) *
    (J * ∑ y ∈ Kᶜ, weight (g.dist x) (rate p s D m M) (kernelExponent p) y)
  have hcomm (x) (_ : x ∉ Sᶜ) (O) (hO : O ∈ supportedOperators X {x})
      (ho : O ∈ unitary (Matrix (Config X) (Config X) ℂ)) :
      ‖star W * U * O - O * (star W * U)‖ ≤ ε x := by
    have hρ : g.IsDistance (g.dist x) := by
      intro u v
      have h := g.triangle x v u
      rwa [g.symm v u, add_comm] at h
    have h := he _ hρ {x} (by simp [g.refl]) O hO
    rw [CStarRing.norm_of_mem_unitary ho] at h
    rw [norm_commutator_relative hU.1 hW]
    exact h
  obtain ⟨Y, hy, hY, h⟩ := exists_local_unitary
    (mul_mem (Unitary.star_mem hW) hU.1) Sᶜ ε hcomm
  refine ⟨Y, hy, hY, ?_⟩
  have heq : U - W * Y = W * (star W * U - Y) := by
    rw [mul_sub, ← mul_assoc, Unitary.mul_star_self_of_mem hW, one_mul]
  rw [heq, CStarRing.norm_mem_unitary_mul _ hW]
  refine h.trans_eq ?_
  simp only [compl_compl, ε, ← mul_sum]
  unfold J
  ring

/-- **Factorization of the spectral flow.** Let `U` be a transport along Hermitian `H t` in the
direction `F`, where `F` and the `H t`, `0 ≤ t < 1`, are sums of terms of range one and norm at most
`M`. Let `p ≥ 1`, `s > 0`, and let every site outside `K` have distance at least `d ≥ 0` from every
site of `S`. There are unitaries `W` supported in `K` and `Y` supported in the complement of `S`
with `‖U - W Y‖ ≤ C |S| exp (-(κ / (2 p)) d ^ (p / (p + 1)))`, where
`C = factorizationCost p s D m M` and `κ = rateBase s D m M`. -/
theorem IsTransport.factor (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (K S : Finset V) (hd : 0 ≤ d)
    (hsep : ∀ x ∈ S, ∀ y ∉ K, d ≤ g.dist x y) :
    ∃ W ∈ supportedOperators X K, W ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
      ∃ Y ∈ supportedOperators X Sᶜ, Y ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
        ‖U - W * Y‖ ≤ factorizationCost p s D m M * S.card *
          Real.exp (-(rate p s D m M / 2 * d ^ kernelExponent p)) := by
  obtain ⟨W, hw, hW, h⟩ := hU.factor_pairs hp hs hD hM hH hT hF K
  obtain ⟨Y, hy, hY, he⟩ := h S
  refine ⟨W, hw, hW, Y, hy, hY, he.trans ?_⟩
  have hJ := generatorStrength_nonneg hs hD m hM
  have htail := g.sum_weight_tail_le hD (rate_pos hp hs D m hM) (kernelExponent_pos hp) hd
    S Kᶜ (fun x hx y hy ↦ hsep x hx y (mem_compl.1 hy))
  rw [sum_comm] at htail
  have hsym (x y) : weight (g.dist x) (rate p s D m M) (kernelExponent p) y =
      weight (g.dist y) (rate p s D m M) (kernelExponent p) x := by rw [weight, weight, g.symm]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) htail) (by positivity)) ?_
  · exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ hsym x y
  · exact le_of_eq (by unfold factorizationCost localizationCost; ring)

end ManyBody.SpectralFlow

end
