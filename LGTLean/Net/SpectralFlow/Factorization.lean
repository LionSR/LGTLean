/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.LocalPolar
import LGTLean.Net.SpectralFlow.Restriction

/-!
# Splitting spectral transport into two local unitaries

Given a core `S` inside a larger set `K`, split transport into a unitary on `K` times
one on the complement of `S`. Only the buffer is shared. The approximation is in operator
norm on the full Hilbert space. It therefore gives a single approximation valid on
superpositions, without decomposing a local observable into matrix elements.

This belongs with spectral flow in QICLean once the net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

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

/-- Cost per original site in the two-unitary factorization. -/
def factorizationCost (p : ℕ) (s D : ℝ) (m : ℕ) (M : ℝ) :=
  3 * generatorStrength s D m M * localizationCost p s D m M

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {p m : ℕ} {D s M d : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}

/-- **Splitting with a sum over pairs.** The factor on `K` works simultaneously for
all choices of the core. No disjointness or separation assumption is needed here. -/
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

/-- **Two-unitary factorization of spectral flow.** If the distance from the core to
the exterior is at least `d`, the error is linear in the size of the core and stretched
exponentially small in `d`. -/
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
