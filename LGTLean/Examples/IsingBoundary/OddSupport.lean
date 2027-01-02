/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointEigen
import LGTLean.Examples.IsingBoundary.Ground

/-!
# Support and parity of the odd column

The two columns have disjoint support, by the zero odd moment at
the empty mask and the ratio inequality. The odd column is nonzero
at every odd mask since the even column is positive at all pairs.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv pairCharge)
open Z2 (flipAll)

variable {L : ℕ} [NeZero L]
  {h g : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {a b t : ℝ}

local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

theorem IsJoint.disjoint (hj : IsJoint h g) {v : 𝕊} (hv : g v ≠ 0) : h v = 0 := by
  have he := hj.ratios.2 v v
  rw [twice, hj.zero] at he
  have hp := lt_of_le_of_ne (hj.ratios.1 v) hv.symm
  exact (nonpos_of_mul_nonpos_right he hp).antisymm (hj.moment.nonneg _)

theorem IsJoint.odd_support (hj : IsJoint h g) (hp : ∀ x y, 0 < h (pairCharge x y))
    {f : 𝕌 → ℝ} (hf : ∀ U, f (flipAll U) = -f U)
    (u : 𝕊) (hz : g u = 0) : amplitude f u = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hj.ne.2
  have hs : h (u + v) = 0 := by
    have hc := hj.ratios.2 v (u + v)
    rw [add_left_comm, twice, add_zero, hz] at hc
    have ht := lt_of_le_of_ne (hj.ratios.1 v) hv.symm
    exact (nonpos_of_mul_nonpos_right hc ht).antisymm (hj.moment.nonneg _)
  have he (U : 𝕌) : chi u (signEquiv ∘ flipAll U) = chi u (signEquiv ∘ U) := by
    rw [← cancel_pair u v, chi_add (u + v) v, chi_add (u + v) v,
      odd_if_zero hj.moment hp (u + v) hs, odd_if_zero hj.moment hp v (hj.disjoint hv), neg_mul_neg]
  have hc := sum_flipAll fun U ↦ chi u (signEquiv ∘ U) * f U
  simp only [he, hf, mul_neg, sum_neg_distrib] at hc
  rw [amplitude_apply]
  linarith only [hc]

theorem IsJoint.odd_inverse (hj : IsJoint h g) (hp : ∀ x y, 0 < h (pairCharge x y))
    (he : squareAction L a b g = t • g) :
    ∃ f : 𝕌 → ℝ, f ≠ 0 ∧ amplitude f = g ∧ (∀ U, f (flipAll U) = -f U) ∧
      periodicMatrix L a b *ᵥ f = (t - squareOffset L a b) • f := by
  let c := (Fintype.card ((Fin 2 → ZMod L) → ℤˣ) : ℝ)
  let f (U : 𝕌) := ∑ u, chi u (signEquiv ∘ U) * g u / c
  have hf : amplitude f = g := amplitude_inverse g
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · intro hn
    rw [hn, map_zero] at hf
    exact hj.ne.2 hf.symm
  · intro U
    unfold f
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hz : g u = 0
    · simp [hz]
    rw [odd_if_zero hj.moment hp u (hj.disjoint hz), neg_mul, neg_div]
  apply amplitude_injective
  have hc := amplitude_intertwine a b f
  rw [hf, he] at hc
  rw [map_smul, hf, sub_smul, hc, add_sub_cancel_right]

end LGT.Ising.Boundary
